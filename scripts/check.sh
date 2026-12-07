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
if [[ "$version" != "rulean 0.2.0" ]]; then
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

echo "==> fuzz"
lake env lean Rulean/Fuzz.lean

echo "全部檢查通過"
