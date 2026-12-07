# Rulean 開發路線圖

本文件規劃 Rulean 從目前版本到 `v1.0` 的演進方向。版本號採用語意化版本：
`v0.x` 期間不保證 API 與 `.ir` 格式穩定；`v1.0` 之後才承諾向後相容。

## 現況（v1.0.0）

目前專案已具備：

- λRC 核心指令：`case`、`jmp`/`jdecl`、`ctor`、`proj`、`reset`/`reuse`、`set`/`setTag`
- 純量欄位：`sset`/`sproj`、`uset`/`uproj`
- 閉包：`pap`、`ap`，含部分套用與過量套用
- 引用計數：`inc`/`dec`、`isShared`，與 Lean runtime 的快路徑／複製語意一致
- 外部函式：`Nat`、`Int`、無號整數、`Float`/`Float32`、`ByteArray`、常用 `String`/`Array`、完整 IO
- IO：即時輸出、按需求讀 stdin、環境變數、`IO.getArgs`、虛擬檔案系統（含 `Handle`）、
  `IO.Error` 顯示、`IO.Process.exit`
- `.ir` 格式 `2`、獨立執行器 `rulean`、打包工具 `rulean-build`
- CLI：`--trace`、`--max-steps`、`--max-heap`、`--entry`、`--env`、`--stats`、`--`
- 效能：`execBody` 指令迴圈、尾呼叫最佳化、非尾呼叫續延堆疊、`HashMap` 堆積、free list、`--stats`
- 文件：`doc/architecture.md`、`doc/ir-format.md`、`doc/externs.md`、`doc/lean-upgrade.md`
- 穩定承諾：`.ir` 格式 `2` 與公開 API 自 `v1.0.0` 起向後相容
- 測試：`72/72` 通過，Lean toolchain 為 `v4.36.0`

主要缺口：

- `struct`/`union` 型別仍只支援部分執行語意
- 外部函式覆蓋率有限，`HashMap`、`Thunk`、`Task` 尚未支援
- 檔案 IO 是虛擬檔案系統，尚未直接存取真實檔案
- `IO.getArgs` 在 Lean `v4.36.0` 尚不存在（執行器已支援此外部函式）
- 錯誤訊息缺少 IR 位置與完整作業系統錯誤碼

這些缺口都是**功能**缺口，不影響格式與 API 的穩定承諾；
擴充時遵循語意化版本規則（新功能提升次要版本，不相容變更提升主版本）。

---

## 版本總覽

| 版本 | 主題 | 重點 |
| --- | --- | --- |
| `v0.1.1` | 4.36 相容性維護 | 修正 IR API 變更、補文件、建立回歸測試 |
| `v0.2.0` | 可觀測性與可靠性 | CLI、執行軌跡、資源上限、CI、golden tests |
| `v0.3.0` | 完整 IR 語意 | `struct`/`union`、所有 `IRType`、邊界案例對齊 Lean runtime |
| `v0.4.0` | 標準函式庫覆蓋 | `Int`、`Char`、`ByteArray`、`Float32`、更多 `String`/`Array`、`Thunk`/`Task` |
| `v0.5.0` | 即時 IO 與檔案系統 | 串流 stdin/stdout/stderr、輸出保序、檔案與 Handle |
| `v0.6.0` | 效能與規模 | 尾呼叫、堆積結構、基準測試、大型程式 |
| `v1.0.0` | 穩定版 | 格式穩定、相容性矩陣、公開 API、完整文件 |

---

## v0.1.1：4.36 相容性維護

**目標**：把 Lean `v4.36.0` 的相容性修正固化，避免下次升級重蹈覆轍。

工作項目：

- [x] `lean-toolchain` 升級到 `v4.36.0`
- [x] 修正 `String.mk` → `String.ofList`、`String.drop` 回傳 `String.Slice`
- [x] `IR.Arg.irrelevant` → `IR.Arg.erased`
- [x] 移除已刪除的 `IR.FnBody.mdata`
- [x] 支援 `IRType.void`/`tagged`/`struct`/`union` 的序列化
- [x] 修正 `IO.getStdin`/`getStdout`/`getStderr` 在 4.36 的回傳慣例
- [x] 把上述相容性知識寫進 `doc/lean-upgrade.md`
- [x] 建立 `scripts/check.sh`：`lake build` + `lake env lean Rulean/Test.lean`
- [x] 在 README 標註目前支援的 Lean 版本

**驗收標準**：

- 全新環境執行 `lake build && lake env lean Rulean/Test.lean` 可得到 `44/44 通過`
- 升級 Lean 時只需修改集中管理的相容層與測試，而非散落各處的 pattern match

---

## v0.2.0：可觀測性與可靠性

**目標**：讓失敗可診斷、執行可限制、回歸可自動偵測。

工作項目：

- CLI 改善
  - `rulean --help`、`--version`
  - `rulean --trace`：印出函式呼叫、`case` 分支、配置／釋放事件
  - `rulean --max-steps N`：執行步數上限，超過即失敗，避免無限迴圈
  - `rulean --max-heap N`：堆積物件數上限
  - `rulean --entry NAME`：覆蓋 `.ir` 內的入口函式
- 錯誤診斷
  - 錯誤訊息附上目前函式、變數、指令種類與最近 N 步軌跡
  - 區分「IR 格式錯誤」、「未實作外部函式」、「執行期型別錯誤」、「資源耗盡」
- `.ir` 格式
  - 格式版本提升到 `2`，保留 `DeclInfo`（目前解碼後 `maxJp`/`maxVar` 被重設為 0）
  - 加入簡單 checksum 或長度欄位，拒絕截斷檔案
  - 明確拒絕未知指令與未知外部函式，而不是執行到一半才失敗
- 測試與 CI
  - 建立 GitHub Actions：建置、測試、格式檢查
  - golden tests：固定輸入的 IR 輸出快照
  - 序列化 property test：任意合法 IR 編碼後解碼應等價
  - 解碼器 fuzzing：確保損壞輸入不會 panic 或無限迴圈

**驗收標準**：

- 所有執行失敗都有可理解的錯誤分類與軌跡
- CI 在每個 PR 上執行並阻擋回歸
- 給定 `--max-steps` 時，任何程式都能在有限時間內結束

---

## v0.3.0：完整 IR 語意

**目標**：讓解譯器對 Lean IR 的語意覆蓋率接近完整，而不只是目前測試過的路徑。

工作項目：

- `struct`/`union` 執行語意
  - `Expr.ctor` 產生 `struct`/`union` 值（目前一律當成堆積物件）
  - `Expr.proj` 從 `struct`/`union` 取值
  - 多值回傳與 `ret` 的線性使用規則
  - `sset`/`uset` 與 `struct` 欄位互動
- 型別完整度
  - 所有 `IRType`：`float32`、`usize`、`void`、`tagged`、`erased`、`struct`、`union`
  - `Param.borrow` 的別名／所有權語意
  - `usize` 與 32/64 位元差異
- 邊界案例
  - `reset`/`reuse` 在共享、獨占、零欄位、多層巢狀下的行為
  - `isShared` 對純量、`tagged`、`tobject` 的處理
  - `inc`/`dec` 的 `c` 與 `persistent` 旗標
  - 迴圈與 join point 的變數遮蔽
- 正確性驗證
  - 建立 differential test：同一批純函式分別用 Lean 原生執行與 Rulean 執行，比對結果
  - 以 Lean 編譯器產生的 IR 為 golden，避免手寫測試遺漏

**驗收標準**：

- 覆蓋 `struct`/`union` 的測試案例通過
- 至少 30 個純函式的差分測試與 Lean 原生結果一致
- 文件中明列仍不支援的 IR 邊界與原因

---

## v0.4.0：標準函式庫覆蓋

**目標**：讓常見的 Lean 程式不需要修改就能被 Rulean 執行。

工作項目：

- 基本型別
  - `Int`：加減乘除、比較、轉換、`natAbs`、`toString`
  - `Char`/`Bool`：比較、轉換、`toString`
  - `Float32`：與 `Float` 對稱的運算與格式化
  - `ByteArray`：建立、長度、讀寫、append
- `String`/`Array` 補齊
  - `String`：`take`/`drop`/`extract`/`split`/`trim`/`toList`/`fromList` 等常用函式
  - `Array`：`get`/`set`/`usize`/`append`/`extract`/`foldl` 等常用函式
- 延遲與並行
  - `Thunk`：`get`/`mk`，含共享與強制求值
  - `Task`：先支援單執行緒語意，之後再評估真正的並行
- 外部函式登錄機制
  - 把 `externTable` 重構為可登錄的 registry，依名稱前綴分組
  - 讓使用者能在自己的模組註冊額外外部函式，而不必修改 `Rulean/Extern.lean`

**驗收標準**：

- 一組「真實小程式」能直接執行，例如 JSON 風格字串處理、陣列統計、簡單格式化
- 未支援的外部函式會在打包階段被列出，而不是執行到一半才失敗

---

## v0.5.0：即時 IO 與檔案系統

**目標**：讓 IO 行為接近真實程式，而不是批次模擬。

工作項目：

- 串流 IO
  - stdout/stderr 即時輸出，並保留兩者交錯順序（至少在同一緩衝區內保序）
  - stdin 改為按需求讀取，不再一次讀完
  - 支援互動式輸入與 EOF 處理
- 檔案 IO
  - `IO.FS.Handle`：`open`/`read`/`write`/`close`/`seek`
  - `IO.FS.readFile`/`writeFile`
  - 路徑與權限錯誤對應到 `IO.Error`
- 程式環境
  - 命令列參數 `IO.getArgs`
  - 環境變數 `IO.getEnv`
  - 離開碼與 `IO.Process.exit`
- IO 錯誤
  - 完整對應 `IO.Error` 各建構子的顯示格式
  - 保留錯誤發生位置與作業系統錯誤碼

**目前進度（v0.7.0）**：

- [x] stdout/stderr 即時輸出（交錯順序遵循宿主緩衝，與原生 Lean 一致）
- [x] stdin 按需求讀取
- [x] `IO.FS.readFile`/`writeFile`/`readBinFile`/`writeBinFile`（虛擬檔案系統）
- [x] `IO.FS.Handle`：`mk`/`putStr`/`write`/`getLine`/`read`/`flush`/`rewind`/`truncate`/`isTty`
- [x] `IO.getEnv`、`IO.getArgs`（`--` CLI 參數）、`IO.Process.exit` 與離開碼
- [x] 常見 `IO.Error` 建構子的顯示格式
- [ ] 真實檔案存取（目前為虛擬檔案系統）
- [ ] `IO.Error` 完整格式與 OS 錯誤碼

**驗收標準**：

- `echo`、`cat`、`wc` 等小工具可以用 Rulean 執行
- stdin/stdout/stderr 的互動與重導向行為與原生 Lean 程式一致或已明確記錄差異

---

## v0.6.0：效能與規模

**目標**：讓 Rulean 能執行較大的程式，並提供可比較的效能數據。

工作項目：

- 執行模型
  - 尾呼叫最佳化或 trampoline，避免深遞迴爆 stack
  - 將 `execBody` 的遞迴改為明確的指令迴圈
  - 減少 `Value` 與 `Kind` 的配置與複製
- 堆積
  - 以陣列或 `HashMap` 取代 `RBMap`，降低配置成本
  - 位址重用或 free list，避免長期執行時位址單調成長
  - 提供 `--stats`：配置次數、釋放次數、峰值物件數、指令數
- 基準測試
  - 建立 `bench/`：列表處理、陣列操作、閉包、IO
  - 記錄每次版本的執行時間與記憶體，避免效能回歸
- 大程式測試
  - 以 Lean 標準函式庫中的小模組為壓力測試

**目前進度（v0.6.0）**：

- [x] `execBody` 改為明確的指令迴圈
- [x] 尾呼叫最佳化（`let x := f ...; ret x`）
- [x] 堆積改用 `HashMap`
- [x] free list 重用位址
- [x] `--stats`：指令、配置、釋放、峰值、目前物件數
- [x] `scripts/bench.sh` 基準腳本
- [x] 深尾遞迴測試（200000）
- [x] 非尾呼叫的續延堆疊（`Cont`）：深非尾遞迴不爆宿主堆疊（`sumTo` 100000）
- [ ] 大程式與標準函式庫壓力測試

**驗收標準**：

- 基準測試有可重現的數據與比較報告
- 深度遞迴程式不會因宿主語言的 stack 限制而失敗

---

## v1.0.0：穩定版

**目標**：承諾穩定的格式與 API，讓外部使用者可以依賴 Rulean。

**目前進度（v1.0.0）**：

- [x] `.ir` 格式 `2` 凍結（規格見 `doc/ir-format.md`，版本 `1` 仍可讀取）
- [x] 公開 API 承諾（`Rulean.Heap`/`Interp`/`Serialize`/`Extern`，見 `doc/architecture.md`）
- [x] 相容性矩陣（README）
- [x] `doc/architecture.md`：架構、執行模型、擴充方式
- [x] `doc/ir-format.md`：格式規格
- [x] `doc/externs.md`：外部函式清單與語意
- [x] README：穩定承諾、文件索引
- [ ] 遷移工具（目前版本 `1` → `2` 差異極小，重新打包即可）

原始工作項目（規劃時的清單，供對照）：

- `.ir` 格式 `1.0`：凍結語法，提供遷移工具（→ 格式 `2` 已凍結；遷移工具未做，重新打包即可）
- 公開 API：`Rulean.Interp`、`Rulean.Serialize`、外部函式 registry 的穩定介面（→ 已承諾）
- 相容性矩陣（→ 已列入 README）
- 文件（→ architecture/ir-format/externs/lean-upgrade 都已就位）
- 使用者體驗
  - 安裝說明、範例集、疑難排解（→ README；範例集未做）
  - 清楚的錯誤代碼與訊息（→ 錯誤分類見 `doc/architecture.md`；錯誤代碼未做）

**驗收標準**：

- 外部專案可以在不修改原始碼的情況下，使用固定版本的 Rulean 執行 `.ir`
- 所有公開 API 有文件與回歸測試
- 格式與語意變更遵循語意化版本規則

---

## 長期方向（v1.0 之後）

以下是探索性方向，尚未排入具體版本：

- **資源沙箱**：對不受信任的 `.ir` 限制 CPU、記憶體、IO 權限
- **執行軌跡視覺化**：輸出可被瀏覽器或圖形工具檢視的執行圖
- **多個 Lean 版本並存**：以 adapter 隔離 `Lean.IR` API 變更
- **原生後端**：把 IR 編譯成 C 或 LLVM，而不是解譯（與專案「學習解譯器」的定位不同，需另外評估）
- **WASM 執行環境**：讓 `.ir` 能在瀏覽器中執行

---

## 優先順序與依賴

1. **P0（必須先做）**：`v0.1.1` 的 CI 與回歸測試、`v0.2.0` 的資源上限與錯誤診斷
2. **P1（核心語意）**：`v0.3.0` 的 `struct`/`union` 與 IR 完整度
3. **P1（可用性）**：`v0.4.0` 的常用外部函式、`v0.5.0` 的即時 IO
4. **P2（規模）**：`v0.6.0` 的效能工作
5. **最後**：`v1.0.0` 的格式與 API 凍結

依賴關係：

- `v0.2.0` 的 golden tests 是 `v0.3.0` 差分測試的基礎
- `v0.4.0` 的 registry 是 `v0.5.0` 檔案 IO 與後續外部函式擴充的基礎
- `v0.3.0` 完成前不建議凍結 `.ir` 格式，因為 `struct`/`union` 可能改變表示法

---

## 非目標

為避免範圍膨脹，以下項目暫不列入近期路線圖：

- 完整的 Lean 標準函式庫模擬（只支援實際使用到的外部函式）
- 真正的多執行緒 `Task` 排程
- 原生碼產生或 JIT
- 取代 Lean 官方的編譯器或 runtime
- 圖形介面

---

## 版本發布檢查清單

每個版本發布前應確認：

- [ ] `lake build` 成功
- [ ] `lake env lean Rulean/Test.lean` 全部通過
- [ ] CI 綠燈
- [ ] README 與 `doc/` 已更新
- [ ] 新支援的外部函式已列入文件
- [ ] 已知限制已更新
- [ ] `.ir` 格式若有變更，已提升格式版本並提供遷移說明
