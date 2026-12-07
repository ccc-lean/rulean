#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

echo "==> lake build"
lake build

echo "==> lake env lean Rulean/Test.lean"
lake env lean Rulean/Test.lean

echo "==> 端到端：rulean-build + rulean"
tmpdir="$(mktemp -d)"
trap 'rm -rf "$tmpdir"' EXIT
lake exe rulean-build Rulean.Samples mainIO -o "$tmpdir/main.ir"
actual="$(lake exe rulean "$tmpdir/main.ir")"
expected=$'hello\nn = 3\ndone\nsum = 6'
if [[ "$actual" != "$expected" ]]; then
  echo "端到端輸出不符" >&2
  printf 'expected:\n%s\nactual:\n%s\n' "$expected" "$actual" >&2
  exit 1
fi

echo "==> CLI"
version="$(lake exe rulean --version)"
if [[ "$version" != "rulean 0.7.0" ]]; then
  echo "--version 輸出不符: $version" >&2
  exit 1
fi
if lake exe rulean --max-steps 1 "$tmpdir/main.ir" >/dev/null 2>"$tmpdir/limit.err"; then
  echo "--max-steps 未觸發資源上限" >&2
  exit 1
fi
grep -q "資源耗盡" "$tmpdir/limit.err"
lake exe rulean --trace "$tmpdir/main.ir" >/dev/null 2>"$tmpdir/trace.err"
grep -q "執行完成" "$tmpdir/trace.err"
lake exe rulean --stats "$tmpdir/main.ir" >/dev/null 2>"$tmpdir/stats.err"
grep -q "\[統計\]" "$tmpdir/stats.err"

lake exe rulean-build Rulean.Samples writeReadIO -o "$tmpdir/write.ir"
write_out="$(lake exe rulean "$tmpdir/write.ir")"
if [[ "$write_out" != "hello" ]]; then
  echo "虛擬檔案讀寫輸出不符: $write_out" >&2
  exit 1
fi

lake exe rulean-build Rulean.Samples exitIO -o "$tmpdir/exit.ir"
set +e
lake exe rulean "$tmpdir/exit.ir"
exit_code=$?
set -e
if [[ "$exit_code" != "3" ]]; then
  echo "IO.Process.exit 離開碼不符: $exit_code" >&2
  exit 1
fi

echo "==> fuzz"
lake env lean Rulean/Fuzz.lean

echo "全部檢查通過"
