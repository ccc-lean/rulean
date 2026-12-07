#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

tmpdir="$(mktemp -d)"
trap 'rm -rf "$tmpdir"' EXIT

echo "==> lake build"
lake build >/dev/null

echo "==> 打包 benchMain（deepTail 1000000）"
lake exe rulean-build Rulean.Samples benchMain -o "$tmpdir/bench.ir" >/dev/null

for i in 1 2 3; do
  echo "--- 第 $i 次 ---"
  /usr/bin/time -p lake exe rulean --stats "$tmpdir/bench.ir"
done

echo "==> 打包 benchNonTail（sumTo 100000，非尾遞迴）"
lake exe rulean-build Rulean.Samples benchNonTail -o "$tmpdir/nontail.ir" >/dev/null
out="$(/usr/bin/time -p lake exe rulean --stats "$tmpdir/nontail.ir" 2>"$tmpdir/nontail.err")"
cat "$tmpdir/nontail.err"
if [[ "$out" != "5000050000" ]]; then
  echo "benchNonTail 輸出不符: $out" >&2
  exit 1
fi
