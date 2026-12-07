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

echo "全部檢查通過"
