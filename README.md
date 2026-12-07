# rulean

一個用 Lean 4 寫的 **Lean IR 解譯器**。它直接讀取 Lean 編譯器產生的 IR（λRC 中間表示），
在解譯器中逐步執行，支援堆積、引用計數、純量欄位、IO，以及常用的外部函式。
可以把程式打包成獨立的 `.ir` 檔，之後用執行器單獨執行，不需要 Lean 環境。

自 `v1.0.0` 起承諾語意化版本穩定：`.ir` 格式（版本 `2`）與公開 API
（`Rulean.Heap`/`Interp`/`Serialize`/`Extern` 的既有函式）向後相容，
不相容的變更會提升主版本號。規格見
[`doc/ir-format.md`](doc/ir-format.md) 與
[`doc/architecture.md`](doc/architecture.md)。

這是一個學習專案，目的是理解 Lean 編譯器的後端如何運作。

## 功能概覽

- **控制流程**：`case`、`jmp`/`jdecl`（join point）、`ret`、`unreachable`
- **資料**：`ctor`、`proj`、`reset`/`reuse`、`del`、`set`/`setTag`
- **純量欄位**：`sset`/`sproj`、`uset`/`uproj`（物件中的 `u8`/`u16`/`u32`/`u64`/`usize` 欄位）
- **閉包**：`pap`、`ap`（含部分套用與過量套用）
- **引用計數**：`inc`/`dec`、`isShared`，原地修改與複製的行為與 Lean runtime 一致
- **Float**：以 `float` 型別執行，數值與格式化都直接呼叫 Lean 原生的實作
- **外部函式**：
  - `Nat`：`add`、`sub`、`mul`、`decEq`、`decLt`、`reprFast`
  - `UInt8`/`UInt16`/`UInt32`/`UInt64`/`USize`：算術、比較、位元運算、位移、轉換（固定寬度的模運算）
  - `Int`：`add`、`sub`、`mul`、`neg`、`natAbs`、`toNat`、`ofNat`、`repr`、比較
  - `String`：`append`、`length`、`push`
  - `Array`：`mkEmpty`、`size`、`push`、`get!`/`getInternal`、`set!`、`append`、`extract`
  - `ByteArray`：`mk`、`size`、`get!`、`set!`、`push`
  - `Float`：`add`、`sub`、`mul`、`div`、`neg`、`sqrt`、`floor`、`ceil`、`exp`、`log`、`sin`、`cos`、比較、`ofNat`、`ofScientific`（浮點數字面值）、`toString`、`toUInt64`
  - `Float32`：與 `Float` 對稱的算術、比較、`ofNat`、`ofScientific`、`toString`、`toUInt64`
  - `IO`：`getStdin`、`getStdout`、`getStderr`、`getEnv`、`getArgs`、`Process.exit`、
    `FS.readFile`/`writeFile`、`FS.readBinFile`/`writeBinFile`、
    `FS.Handle.mk`/`putStr`/`write`/`getLine`/`read`/`flush`/`rewind`/`truncate`/`isTty`、
    以及 `IO.FS.Stream.putStrLn`、`IO.Error.toString`、
    `ByteArray.append`/`copySlice`/`validateUTF8`、`String.ofByteArray`
  - 檔案 IO 目前是**虛擬檔案系統**（存在解譯器堆積中），不會讀寫真實檔案
  - `IO.getArgs` 在 Lean `v4.36.0` 還不存在，程式無法直接呼叫；
    執行器仍提供此外部函式，未來 Lean 版本加入後即可使用
- **外部函式 registry**：`Rulean/Extern.lean` 的 `registry` 集中登錄新增函式，並提供
  `externImplWith` 供之後擴充
- **序列化**：把入口函式與它用到的 IR 打包成 `.ir` 文字檔

## 需求

- [elan](https://github.com/leanprover/elan)（Lean 的版本管理器）
- 不需要手動安裝 Lean：專案根目錄的 `lean-toolchain` 指定了 `v4.36.0`，
  第一次執行 `lake` 時 elan 會自動下載該版本。

### 相容性矩陣

| Lean 版本 | 狀態 |
| --- | --- |
| `v4.36.0` | 完整支援（CI 與本機驗證） |
| `v4.36.x`（patch） | 預期可用，未逐一驗證 |
| 其他版本 | 需要依 [`doc/lean-upgrade.md`](doc/lean-upgrade.md) 調整後驗證 |

升級 Lean 的流程與已知 breaking change 請見
[`doc/lean-upgrade.md`](doc/lean-upgrade.md)。`.ir` 格式與 Lean 版本無關，
用舊版 Lean 打包的檔案可以用新版 Rulean 執行（反之亦然）。

## 建置

```bash
lake build            # 建置 library、執行器 rulean、建置工具 rulean-build
```

若只想建置 library（例如要先跑測試），可以用：

```bash
lake build Rulean
```

## 執行測試

```bash
lake env lean Rulean/Test.lean
```

應該看到 `72/72 通過`。測試涵蓋：

- 第一版的 `sumList`、`sumListAcc`（`case`、`proj`、`fap`）
- join point（`headOr`）
- 原地修改與複製（`addOne`、`buildArr`），並檢查堆積上的物件數量是否正確
- 閉包（`useClosure`）與釋放
- 外部函式（字串、陣列、Nat）
- 純量欄位（`ptSum`、`bumpY`，含共享與獨占兩種情況）
- Float 運算、比較、格式化與浮點數字面值（`fmath`、`fstr`、`ffloor`、`ftoU`）
- UInt 運算（`wrap8` 的模運算、`mixU64` 的位元運算與溢位截斷）
- IO（`helloIO`、`countIO`、`mainIO`、`echoIO` 讀取 stdin、`errIO` 寫入 stderr、`failIO` 的錯誤訊息）
- 序列化往返（編碼 → 解碼 → 執行），以及拒絕損壞的 `.ir` 檔
- v0.2 的執行限制（步數／堆積上限）、執行軌跡與 `DeclInfo` 往返
- v0.3 的差分測試：乘積型別、`Option`、`Except`、巢狀純量結構與 `box`/`unbox`
- v0.4 的 `Int`、`Float32`、`ByteArray`、`Array.set!`/`get`/`append`/`extract`
- v0.5 的輸出保序、環境變數、虛擬檔案讀寫、檔案錯誤、離開碼、
  `IO.getArgs`、`IO.FS.Handle`（寫入／rewind／getLine／read／truncate）
- v0.6 的深尾遞迴（200000）、深非尾遞迴、free list 重用與堆積統計

另外，`Rulean/Run.lean` 會在編譯期執行 `mainIO`，並把它的輸出印到建置紀錄中：

```bash
lake env lean Rulean/Run.lean
```

## 獨立執行（打包成 `.ir` 再執行）

這是最主要的使用方式。分兩步：

**1. 打包**：指定模組、入口函式與輸出檔。入口函式必須是 `IO` 動作（參數只有世界狀態）。

```bash
lake exe rulean-build Rulean.Samples mainIO -o hello.ir
```

`rulean-build` 會載入模組的 Lean 環境，從入口函式開始收集所有會被呼叫到的 IR 宣告，
然後寫入 `hello.ir`。

**2. 執行**：

```bash
lake exe rulean hello.ir
```

輸出：

```
hello
n = 3
done
sum = 6
```

執行器只需要 `.ir` 檔，不會再去讀取 Lean 的 olean 環境。

### 執行器選項

```bash
lake exe rulean --help
lake exe rulean --version
lake exe rulean --trace hello.ir
lake exe rulean --max-steps 1000000 --max-heap 100000 hello.ir
lake exe rulean --entry helloIO hello.ir
lake exe rulean --env PATH hello.ir
lake exe rulean --stats hello.ir
lake exe rulean hello.ir -- arg1 arg2
```

- `--trace`：把最近 100 筆 IR 指令軌跡印到標準錯誤，錯誤發生時也會附在訊息後。
- `--max-steps N`：指令數上限，超過時以「資源耗盡」失敗；`0` 表示不限制。
- `--max-heap N`：堆積物件數上限；`0` 表示不限制。
- `--entry NAME`：覆蓋 `.ir` 檔內記錄的入口函式。
- `--env KEY`：把目前行程的 `KEY` 環境變數提供給程式（可重複）。
- `--stats`：把指令數、配置／釋放次數、峰值與目前物件數印到標準錯誤。
- `-- 參數...`：把 `--` 之後的參數交給程式（`IO.getArgs`）。
- `IO.Process.exit n` 會以離開碼 `n` 結束執行。

`.ir` 格式目前為版本 `2`，會保留 `DeclInfo` 的 `maxJp`／`maxVar`，並以結尾標記
偵測截斷；版本 `1` 的舊檔仍可讀取。

### 標準輸入與標準輸出

- **stdin**：程式呼叫 `getLine` 時才向真正的 stdin 讀取（按需求讀取）。
  測試時也可以在堆積狀態預先放好輸入內容。
- **stdout/stderr**：輸出在產生時就寫到真正的 stdout/stderr（即時輸出）；
  同一條 stream 內的先後順序一定保留，stdout 與 stderr 的交錯順序則遵循宿主的緩衝行為
  （與原生 Lean 程式一致）。

- **stdout 與 stderr**：兩者都在程式結束後才印出，因此兩者之間的先後順序不會保留。
  stdout 印到標準輸出，stderr 印到標準錯誤，可以分別重新導向。

## 撰寫自己的程式

1. 在 `Rulean/` 底下建立你的模組，例如 `Rulean/MyProg.lean`，寫入普通的 Lean 函式。
2. 在 `Rulean.lean` 加入 `import Rulean.MyProg`，讓它被 `lake build` 編譯成 olean。
3. 打包並執行：

```bash
lake build
lake exe rulean-build Rulean.MyProg main -o my.ir
lake exe rulean my.ir
```

入口函式必須是 `IO` 動作，例如 `def main : IO Unit := IO.println "hi"`。
純函式（如 `sumList`）也可以打包，但執行器只會執行 `IO` 入口，純函式的回傳值不會顯示。

## 效能

`execBody` 已改為明確的指令迴圈，並對 `let x := f ...; ret x` 的尾呼叫直接切換函式環境，
因此深尾遞迴不會隨呼叫深度增加宿主堆疊。堆積改用 `HashMap`，並以 free list 重用已釋放的位址。

```bash
./scripts/bench.sh
```

會執行 `deepTail 1000000` 三次，並用 `--stats` 印出指令數、配置／釋放次數與峰值物件數。

## 專案結構

```
rulean/
├── lakefile.toml          # 三個目標：library Rulean、執行器 rulean、建置工具 rulean-build
├── lean-toolchain         # Lean v4.36.0
├── Rulean.lean            # library 根模組，匯入所有子模組
├── Rulean/
│   ├── Heap.lean          # Value、堆積、引用計數、純量欄位
│   ├── Extern.lean        # 外部函式實作與可擴充 registry（Int、Float32、ByteArray、IO 等）
│   ├── Interp.lean        # IR 解譯器：callFn、execBody、runIO 等
│   ├── Serialize.lean     # .ir 格式的編碼/解碼、傳遞閉包收集（reachable）
│   ├── Samples.lean       # 範例 Lean 函式
│   ├── Test.lean          # 測試（68 個案例）
│   ├── Run.lean           # 編譯期執行 mainIO 並印出輸出
│   ├── Fuzz.lean          # 以損壞/截斷輸入測試序列化解碼器
│   └── Dump.lean          # IR 傾印工具：列印指定名稱的 IR（需自行修改名稱清單）
├── scripts/check.sh       # 建置、測試、端到端與 CLI 檢查
├── scripts/bench.sh       # 效能基準：deepTail 1000000、sumTo 100000
├── .github/workflows/     # CI
├── Main.lean              # 執行器 rulean 的入口
└── doc/
    ├── roadmap.md         # 開發路線圖
    ├── architecture.md    # 整體架構、執行模型、公開 API
    ├── ir-format.md       # `.ir` 格式規格（版本 2，已凍結）
    ├── externs.md         # 已支援的外部函式清單
    └── lean-upgrade.md    # 升級 Lean 的流程與已知 breaking change
└── RuleanBuild.lean       # 建置工具 rulean-build 的入口
```

## 設計說明

**IR 從哪裡來**：Lean 編譯器在 `compiler.ir` 的各個 pass 之後，把最終的 IR 存在環境的
`declMapExt` 擴充中。`Lean.IR.findEnvDecl` 可以取出任何宣告，這就是解譯器的輸入。

**世界狀態**：IO 函式的最後一個參數是世界狀態。執行時以 `box(0)` 傳入，
每個 IO 外部函式都把它原樣放進 `EStateM.Result.ok` 回傳，`case` 再檢查 tag 來判斷成功（0）或失敗（1）。

**引用計數**：解譯器照著 IR 中的 `inc`/`dec` 指令維護計數。計數降到 0 時釋放物件並遞迴釋放子值。
`isShared` 依計數判斷，因此 IR 中的快路徑（`set`/`sset` 原地修改）與慢路徑（複製）都會被正確執行。

**建構子表示**：完全沒有欄位的建構子以純量 tag 表示（對應 Lean 的 box）；
只要 `CtorInfo` 含有物件或純量欄位，就會配置堆積物件，即使物件欄位數為 0，
這樣後續的 `sset`/`sproj` 才能正確作用在純量欄位上。

**純量欄位**：物件的純量欄位以位元組位址為鍵存放在物件旁邊的表中。
`sset x[n, off]` 的位址是 `8*n + off`，`uset x[i]` 的位址是 `8*i`，與 Lean 的物件佈局一致。

**UInt 的表示**：所有無號整數都以 Nat 表示，運算後對 `2^寬度` 取模。
這讓 `UInt8` 的 `250 + 10` 得到 `4`，與固定寬度的語意相同。

**IO 錯誤**：`IO` 動作以錯誤結束時，錯誤值是堆積上的 `IO.Error` 物件。
`IO.Error.toString` 是 extern，解譯器把堆積物件轉成字串：`userError` 直接顯示訊息，其餘錯誤種類顯示建構子名稱與欄位。
執行器會印出 `執行失敗: <入口> 以錯誤結束: <訊息>` 並以代碼 1 結束。

**`IO.FS.Stream.putStrLn`**：這個函式在 IR 中是 `extern`，但語意是呼叫 stream 的 `putStr` 閉包，
因此在 `callFn` 中特別處理，而不是放在外部函式表中（外部函式表無法呼叫閉包）。

**序列化格式**：`.ir` 檔是 S-expression 文字，第一行為 `(rulean-ir 1 (name ...) 宣告...)`。
名稱以片段列表表示，數字片段以 `#n` 標記，因此含有點號的名稱也能正確還原。

## 限制

- **外部函式有限**：只實作了上面列出的函式。其他 `extern`（例如 `HashMap`、`Thunk`、`Task`、
  檔案系統、`Float32`、`Float` 的其餘函式）會在執行時報「尚未實作」。
- **IO 錯誤的顯示是近似的**：`userError` 與 Lean 的顯示完全相同，其餘錯誤種類目前只顯示「人類可讀標籤(欄位)」，
  沒有照 Lean 的格式逐一處理。
- **檔案 IO 是虛擬的**：`IO.FS.readFile`/`writeFile`/`Handle` 只操作解譯器堆積中的檔案表，
  不會讀寫真實檔案；路徑與權限的錯誤以 `userError` 近似。
- **`IO.getArgs` 在 Lean `v4.36.0` 不存在**：執行器已實作此外部函式，但程式要等 Lean 提供後才能呼叫。
- **效能**：這是解譯器，沒有任何最佳化，只適合學習與小程式。

## 疑難排解

- **`rulean-build` 找不到模組**：請先執行 `lake build`，讓模組的 `.olean` 檔產生。
- **`找不到 IR 宣告`**：入口函式名稱要寫成完整名稱（例如 `Rulean.Samples` 底下的 `mainIO` 就寫 `mainIO`，
  而不是 `Rulean.Samples.mainIO`）。宣告必須在該模組中定義，而不是只在 import 進來的其他模組中。
- **`extern 函式尚未實作: X`**：你的程式呼叫了上面限制中沒有列出的外部函式。
  可以參考 `Rulean/Extern.lean` 自行加入對應的實作。
- **`不支援的 Expr` 或 `FnBody` 相關錯誤**：目前的 IR 指令已全部支援，若出現此錯誤，請回報。

## 參考

- Lean 4 原始碼：`src/Lean/Compiler/IR/`（特別是 `Basic.lean`、`EmitC.lean`、`ExpandResetReuse.lean`）
- Ullrich & de Moura, *Counting Immutable Beans*（IR 引用計數設計的論文）
