# Rulean 架構

本文說明 Rulean 的整體架構與資料流。對象是想閱讀或修改原始碼的人。

## 整體架構

Rulean 有三個執行檔角色：

```
                 lake build
Lean 原始碼 ────────────────► olean（Lean 編譯器的 IR 已在環境中）

Rulean.Samples mainIO -o hello.ir
        │
        ▼
   rulean-build ── reachable ── encodeProgram ──► hello.ir（S-expression 文字）

lake exe rulean hello.ir
        │
        ▼
      rulean ── decodeProgram ── runM (runIO …) ──► 執行結果
```

- **`rulean-build`**（`RuleanBuild.lean`）：載入 Lean 環境，從入口函式開始以
  `reachable` 收集傳遞閉包內的所有 IR 宣告，用 `encodeProgram` 打包成 `.ir` 文字檔。
- **`rulean`**（`Main.lean`）：讀 `.ir` 檔，`decodeProgram` 解碼，建立 `Prog` 查找表，
  以 `runM (runIO prog entry)` 執行入口 IO 動作。

## 模組

| 模組 | 職責 |
| --- | --- |
| `Rulean/Heap.lean` | `Value`、`Obj`/`Kind`、堆積（`Std.HashMap` + free list）、引用計數、`M` 單體與 `runM` |
| `Rulean/Extern.lean` | 外部函式實作與可擴充 `registry`（Nat/Int/UInt/Float/ByteArray/IO/…） |
| `Rulean/Interp.lean` | IR 解譯器：`callFn`、`execBody`（指令迴圈 + 續延堆疊）、`runIO` |
| `Rulean/Serialize.lean` | `.ir` 格式：S-expression 編碼/解碼、傳遞閉包收集 `reachable` |
| `Rulean/Samples.lean` | 範例 Lean 函式（測試與端到端檢查用） |
| `Rulean/Test.lean` | 72 個測試案例（單元、差分、序列化往返、資源上限） |
| `Rulean/Fuzz.lean` | 解碼器 fuzzing：損壞/截斷輸入只會被拒絕，不會崩潰 |
| `Rulean/Dump.lean` | 開發輔助：印出函式的 IR |
| `Rulean/Run.lean` | 編譯期執行 `mainIO`，把輸出印到建置紀錄 |
| `Main.lean` | `rulean` 執行器的 CLI 入口 |

公開 API（v1.0 起承諾穩定）：

- `Rulean.Heap`：`M`、`runM`、`runM'`、`Heap`、`Value`、`allocObj`、`incVal`/`decVal`
- `Rulean.Interp`：`Prog`、`callFn`、`execBody`、`runIO`
- `Rulean.Serialize`：`encodeProgram`、`decodeProgram`、`reachable`
- `Rulean.Extern`：`registry`、`externImplWith`、`externImpl?`

## 執行模型

### M 單體

```
abbrev M := ExceptT String (StateT Heap IO)
```

- 狀態是整個堆積 `Heap`，錯誤是字串訊息。
- `ExceptT` 在 `StateT` 外層：發生錯誤時仍能取得最後的堆積狀態（`runM` 回傳它）。
- 底層是 `IO`：輸出可以即時寫到真正的 stdout/stderr，stdin 可以按需求讀取；
  測試則把 `streamOutput` 關閉、輸入預先放進堆積，保持純粹可檢查。

### 堆積與引用計數

- `Value`：純量（`nat`/`int`/`float`/`float32`/`str`/`bytes`）直接存放，
  物件以位址 `.ptr addr` 參照；`irrelevant` 對應 erased。
- 堆積是 `Std.HashMap Nat Obj`，位址從 1 遞增；`delObj` 把位址放進 free list 重用。
- `Obj` = 引用計數 `rc` + 內容 `Kind`（`ctor`/`clo`/`arr`）+ 純量欄位表 `sc`。
- `incVal`/`decVal`/`isShared`/`resetVal`/`reuseVal` 對應 Lean runtime 的
  `lean_inc`/`lean_dec`/`lean_is_shared`/`lean_reset`/`lean_reuse`語意：
  獨占（rc = 1）時原地修改，共享時複製。

### 解譯迴圈

`execBody` 是明確的指令迴圈（`while`），維護四個可變狀態：
目前函式 `c`、變數環境 `fr`、join point 環境 `jps`、目前指令 `b`。

- **指令**：`let`/`jdecl`/`jmp`/`inc`/`dec`/`del`/`set`/`setTag`/`case`/`ret`/
  `unreachable`/`sset`/`uset`，逐一就地推進，不會為每個指令遞迴。
- **尾呼叫**：`let x := f …; ret x`（`f` 是一般函式）直接切換函式與環境，不增加堆疊。
- **非尾呼叫**：把返回位置（要綁定的變數、呼叫端環境、剩餘指令）推入顯式的
  `Cont` 續延堆疊，再跳進被呼叫函式；被呼叫端 `ret` 時彈出續延繼續。
  因此深遞迴（不論尾或非尾）都不會爆宿主堆疊。
- **外部函式與閉包**：`callFn` 先查 `externImpl?`，再查 `Prog` 中的 IR 宣告；
  閉包套用（`ap`）由 `applyVal`/`applyClo` 處理，含部分套用與過量套用。

每執行一個指令都會 `tick`：累計步數、檢查 `--max-steps`/`--max-heap` 上限、
（開啟 `--trace` 時）記錄最近 100 筆軌跡。

### IO

- stdout/stderr 的輸出事件除了累積在 `Heap.output`/`errOutput`，
  也記錄在 `events`（保留同一 stream 內的先後順序）。
  `streamOutput` 開啟時（執行器），輸出在產生當下就寫出。
- 檔案系統是**虛擬的**：`Heap.files`（路徑 → 內容）與 `Heap.handles`
  （fd → `VHandle`：路徑、模式、位置）。`IO.FS.*` 與 `IO.FS.Handle.*` 都操作這張表。
- 環境變數與命令列參數來自 CLI（`--env`、`--`），存在 `Heap.env`/`Heap.args`。
- `IO.Process.exit n` 以特殊錯誤訊息 `[離開] n` 中止執行，執行器解讀為離開碼。

## 擴充方式

- **新增外部函式**：在 `Rulean/Extern.lean` 的 `registry` 陣列加一個 `Entry`
  （名稱 + `Array Value → M Value`）。無號整數運算可透過 `uintInfo?`/`uintOp`
  依前綴自動涵蓋；也可以用自己的 registry 呼叫 `externImplWith`。
- **支援新的 IR**：`Rulean/Interp.lean` 的 `evalExpr`/`execBody` 與
  `Rulean/Serialize.lean` 的 `enc*`/`dec*` 是對應的兩端，新增指令時兩邊都要改。
- **升級 Lean**：見 [`lean-upgrade.md`](lean-upgrade.md)。
