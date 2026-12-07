# `.ir` 檔案格式（v1.0，凍結）

`.ir` 檔是**單一 S-expression 的文字檔**（UTF-8，結尾一個換行），
內容為入口函式與其傳遞閉包內的所有 IR 宣告。本文件描述格式版本 `2`，
自 Rulean `v1.0.0` 起凍結：之後的版本保證能讀取本格式。

## 語法

- S-expression：`atom`、`"字串"`、`(元素...)`，以空白分隔。
- 字串支援 `\"`、`\\`、`\n` 三個轉義。
- 名稱以片段列表表示：`(name "Rulean" "Samples" "mainIO")`；
  數字片段以 `#n` 原子表示（例如 `(name "Nat" "#0")` 對應 `Nat.num 0`），
  因此含有點號的名稱也能正確還原。

## 檔案結構

```
(rulean-ir 2 (name …入口函式…) 宣告… end)
```

- 第一個原子固定為 `rulean-ir`。
- 第二個原子是格式版本：`1`（舊版，可讀取但不再產出）或 `2`。
- 第三個元素是入口函式名稱（IO 動作）。
- 之後是宣告列表。
- 版本 `2` 必須以原子 `end` 結尾，用來偵測截斷的檔案。

## 宣告

```
(fdecl (name …) (param…) 回傳型別 本體 (info maxJp maxVar))
(extern (name …) (param…) 回傳型別)
```

- `param`：`(param xN borrow 型別)`，`borrow` 為 `true`/`false`。
- `info` 是版本 `2` 新增；版本 `1` 的 `fdecl` 沒有此欄位，解碼後
  `maxJp`/`maxVar` 為 0（這兩個欄位目前不影響執行）。
- `extern` 宣告記錄參數與回傳型別；執行時由 `Rulean/Extern.lean` 的
  registry 依名稱提供實作。

## 型別

原子：`float`、`float32`、`u8`、`u16`、`u32`、`u64`、`usize`、`erased`、
`object`、`tobject`、`tagged`、`void`。

複合型別：

```
(struct (name …|_) (型別…))
(union (name …) (型別…))
```

## 運算式（`let` 的右邊）

| 形式 | 對應 IR |
| --- | --- |
| `(ctor (info name cidx size usize ssize) (arg…))` | `Expr.ctor` |
| `(reset N xN)` | `Expr.reset` |
| `(reuse xN (info …) reuse? (arg…))` | `Expr.reuse` |
| `(proj N xN)` | `Expr.proj` |
| `(fap (name …) (arg…))` | `Expr.fap` |
| `(pap (name …) (arg…))` | `Expr.pap` |
| `(ap xN (arg…))` | `Expr.ap` |
| `(box 型別 xN)` / `(unbox xN)` | `Expr.box`/`Expr.unbox` |
| `(lit (num N))` / `(lit (str "…"))` | `Expr.lit` |
| `(isShared xN)` | `Expr.isShared` |
| `(sproj N off xN)` / `(uproj N xN)` | 純量欄位讀取 |

`arg` 是 `xN`（變數）或 `_`（erased）。

## 指令（函式本體）

| 形式 | 對應 IR |
| --- | --- |
| `(let xN 型別 運算式 本體)` | `FnBody.vdecl` |
| `(jdecl jN (param…) 本體 本體)` | `FnBody.jdecl` |
| `(jmp jN (arg…))` | `FnBody.jmp` |
| `(set xN N arg 本體)` | `FnBody.set` |
| `(setTag xN cidx 本體)` | `FnBody.setTag` |
| `(inc xN N c p 本體)` / `(dec xN N c p 本體)` | `c`/`p` 為 `c` 與 `persistent` 旗標 |
| `(del xN 本體)` | `FnBody.del` |
| `(case (name …) xN 型別 (alt…))` | `alt` 為 `(alt-ctor (info …) 本體)` 或 `(alt-default 本體)` |
| `(ret arg)` | `FnBody.ret` |
| `(unreachable)` | `FnBody.unreachable` |
| `(sset xN N off xN 型別 本體)` / `(uset xN N xN 本體)` | 純量欄位寫入 |

## 版本政策

- **`1`**：僅供讀取（無 `info`、無 `end`）。
- **`2`**：目前的格式，自 `v1.0.0` 起凍結。未來若需要不相容的變更，
  會提升版本號並保留讀取舊格式的能力。
- 解碼器拒絕：不是 S-expression、版本不支援、缺少 `end`、
  未知的宣告/型別/指令、欄位型別不符、結尾有多餘輸入。
  `Rulean/Fuzz.lean` 會持續驗證損壞與截斷的輸入只會被拒絕，不會崩潰。
