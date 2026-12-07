# 已支援的外部函式（v1.0）

Lean 的 IR 把 `@[extern]` 函式記為 `extern` 宣告。Rulean 在執行時以名稱查
`Rulean/Extern.lean` 的 registry；查不到就回報
`extern 函式尚未實作: X`。本表列出 `v1.0.0` 支援的所有外部函式。

約定：

- **Nat** 在解譯器中以任意精度整數表示，運算不會溢位。
- **UInt8/16/32/64、USize** 以 Nat 表示，運算後對 `2^w` 取模，
  與固定寬度的語意一致。
- **Float/Float32** 直接呼叫 Lean 原生實作，數值與格式化一致。
- 檔案系統是**虛擬的**（解譯器堆積中的檔案表），不會讀寫真實檔案。
- `IO.getArgs` 在 Lean `v4.36.0` 尚不存在，程式無法直接呼叫；
  執行器已實作，未來 Lean 加入後即可使用。

## Nat

`Nat.add`、`Nat.sub`（飽和減法）、`Nat.mul`、`Nat.decEq`、`Nat.decLt`、
`Nat.reprFast`

## 無號整數（UInt8/UInt16/UInt32/UInt64/USize）

每個型別都支援同一組運算，依 `型別.運算` 名稱前綴分派：

- 算術：`add`、`sub`、`mul`、`div`（除以 0 得 0）、`mod`
- 位元：`land`、`lor`、`xor`
- 位移：`shiftLeft`、`shiftRight`（位移量對 `w` 取模）
- 比較：`decEq`、`decLt`、`decLe`
- 轉換：`ofNat`（取模）、`toNat`、`toUInt8`、`toUInt16`、`toUInt32`、
  `toUInt64`、`toUSize`

## Int

`Int.add`、`Int.sub`、`Int.mul`、`Int.neg`、`Int.natAbs`、`Int.toNat`、
`Int.ofNat`、`Int.repr`、`Int.decEq`、`Int.decLt`、`Int.decLe`

## String

`String.append`、`String.length`、`String.push`、`String.ofByteArray`

## Array

`Array.mkEmpty`、`Array.size`、`Array.push`（獨占時原地修改，共享時複製）、
`Array.get!`/`Array.getInternalBorrowed`/`Array.getInternal`、`Array.set!`、
`Array.append._redArg`、`Array.extract._redArg`

## ByteArray

`ByteArray.mk`、`ByteArray.size`、`ByteArray.get!`、`ByteArray.set!`、
`ByteArray.push`、`ByteArray.append`、`ByteArray.copySlice`、
`ByteArray.emptyWithCapacity`、`ByteArray.validateUTF8`

## Float

`Float.add`、`Float.sub`、`Float.mul`、`Float.div`、`Float.neg`、
`Float.sqrt`、`Float.floor`、`Float.ceil`、`Float.exp`、`Float.log`、
`Float.sin`、`Float.cos`、`Float.decLt`、`Float.decLe`、`Float.beq`、
`Float.ofNat`、`Float.ofScientific`（浮點數字面值）、`Float.toString`、
`Float.toUInt64`

## Float32

與 `Float` 對稱：`add`、`sub`、`mul`、`div`、`neg`、`sqrt`、`floor`、`ceil`、
`exp`、`log`、`sin`、`cos`、`decLt`、`decLe`、`beq`、`ofNat`、`ofScientific`、
`toString`、`toUInt64`

## IO

- 串流：`IO.getStdin`、`IO.getStdout`、`IO.getStderr`
  （回傳 `IO.FS.Stream` 物件；`putStr` 經由閉包呼叫
  `Rulean.stdoutPutStr`/`Rulean.stderrPutStr`/`Rulean.stdinGetLine`）
- `IO.FS.Stream.putStrLn`：特殊處理，需套用 stream 內的閉包
- 環境：`IO.getEnv`（由 `--env KEY` 提供）、`IO.getArgs`（由 `--` 之後的參數提供）
- 離開：`IO.Process.exit n`（以離開碼 `n` 結束）
- 檔案（虛擬）：`IO.FS.readFile`、`IO.FS.writeFile`、`IO.FS.readBinFile`、
  `IO.FS.writeBinFile`
- 檔案 handle（虛擬）：`IO.FS.Handle.mk`、`IO.FS.Handle.putStr`、
  `IO.FS.Handle.write`、`IO.FS.Handle.getLine`、`IO.FS.Handle.read`、
  `IO.FS.Handle.flush`、`IO.FS.Handle.rewind`、`IO.FS.Handle.truncate`、
  `IO.FS.Handle.isTty`（回傳 false）
- 錯誤顯示：`IO.Error.toString`（`userError` 顯示訊息本身；
  其餘建構子顯示人類可讀標籤與欄位，例如
  `no such file or directory("x.txt", 2, "_")`）

## 未支援

其他所有 `extern`（例如 `HashMap`、`Thunk`、`Task`、真實檔案系統、
`IO.FS.createTempFile` 等）會在**執行時**報
`extern 函式尚未實作: X`。新增方式見
[`architecture.md`](architecture.md) 的「擴充方式」。
