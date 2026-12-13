#!/usr/bin/env bash
# Usage: bash run.sh /path/to/covariant137.json output-directory [jobs] [--pilot]
set -euo pipefail
umask 077
boundary=$(realpath "$1")
out=$(realpath -m "$2")
jobs=${3:-1}
py=${PYTHON:-python3}
cd "$(dirname "$0")"
mkdir -p "$out"
echo "Launcher PID $$ on $(hostname), $(date -u +%FT%TZ)"
pwd
echo "Python $py"
g++ --version | head -n1
g++ -std=c++17 -O3 -fPIC -fopenmp-simd -march=native -mprefer-vector-width=512 -Wall -Wextra -shared rigorous.cpp -o rigorous.so
sha256sum *.py rigorous.cpp rigorous.so "$boundary"
children=()
for ((i=0; i<jobs; ++i)); do
  /usr/bin/time -v "$py" -B -u measure.py "$boundary" "$out" --shards "$jobs" --shard "$i" "${@:4}" >"$out/shard-$i.log" 2>&1 &
  children+=("$!")
done
echo "children ${children[*]}"
ret=0
for child in "${children[@]}"; do
  wait "$child" || ret=1
done
echo "exit $ret $(date -u +%FT%TZ)"
exit "$ret"
