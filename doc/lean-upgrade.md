# 升級 Lean 的工具鏈

Rulean 直接依賴 `Lean.IR` 的內部結構，因此升級 Lean 版本時通常需要同步調整。
本文件記錄升級流程與已知的 breaking change。

## 目前支援版本

- `v4.36.0`（`lean-toolchain`）

## 升級步驟

1. 修改 `lean-toolchain` 為目標版本。
2. 執行 `lake build`，記錄所有編譯錯誤。
3. 到 Lean 原始碼確認變更：
   - `src/lean/Lean/Compiler/IR/Basic.lean`
   - `src/lean/Lean/Compiler/IR/Format.lean`
   - `src/lean/Init/System/IO.lean`
4. 優先修正 `Rulean/Serialize.lean` 的型別與指令編碼，再修正 `Rulean/Interp.lean`。
5. 執行 `scripts/check.sh`，確認建置與測試都通過。
6. 更新 `README.md`、`doc/roadmap.md` 與本文件的版本資訊。

## 已知變更（v4.22 → v4.36）

### `String`

- `String.mk` 已棄用，改用 `String.ofList`。
- `String.drop` 回傳 `String.Slice`，需要 `.toString` 才能當成 `String` 使用。

### `Lean.IR.Arg`

- `Arg.irrelevant` 改名為 `Arg.erased`。

### `Lean.IR.FnBody`

- 移除 `FnBody.mdata`，解譯器與序列化不再處理此建構子。

### `Lean.IR.DeclInfo`

- 新增必要欄位 `maxJp`、`maxVar`，不能再使用空的 `{}` 建構。
- 序列化時應保留這些欄位，避免解碼後資訊遺失。

### `Lean.IR.IRType`

- `IRType.irrelevant` 改名為 `IRType.erased`。
- 新增 `void`、`tagged` 等建構子，序列化需明確處理。
- `struct`/`union` 帶有欄位型別陣列，需要遞迴編碼。

### IO 外部函式

- `IO.getStdin`、`IO.getStdout`、`IO.getStderr` 的 IR 呼叫端會直接對回傳值做
  `proj`，因此解譯器的外部函式必須直接回傳 stream，而不是包成
  `EStateM.Result.ok`。
- `IO.println` 在 4.36 會透過 `IO.print` 取得 stream 的 `putStr` 閉包，
  不再直接呼叫 `IO.FS.Stream.putStrLn`。

## 常見錯誤與對策

| 錯誤 | 原因 | 對策 |
| --- | --- | --- |
| `Unknown constant Lean.IR.Arg.irrelevant` | 建構子改名 | 改用 `.erased` |
| `Unknown constant Lean.IR.FnBody.mdata` | 建構子移除 | 刪除對應分支 |
| `String.Slice` 與 `String` 型別不符 | `drop`/`take` 回傳 slice | 加 `.toString` |
| `EmptyCollection IR.DeclInfo` | `DeclInfo` 新增欄位 | 明確填入 `maxJp`/`maxVar` |
| `欄位 N 越界` | IO 回傳慣例改變 | 外部 IO 函式直接回傳值 |
| `不支援的型別（struct/union）` | 新增 `IRType` 或未處理 `void`/`tagged` | 補上型別編碼 |

## 回歸檢查

```bash
scripts/check.sh
```

腳本會執行：

- `lake build`
- `lake env lean Rulean/Test.lean`
- 以 `Rulean.Samples.mainIO` 做一次端到端打包與執行

若升級後測試數量增加，請一併更新 README 與本文件。
