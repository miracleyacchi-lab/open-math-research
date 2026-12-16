#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -f "$build/replay"; rmdir "$build"' EXIT
c++ -O3 -std=c++17 replay.cpp -o "$build/replay"
for layout in seeds/*.in;do
 tag=${layout#seeds/}
 tag=${tag%-K*}
 nonzero=1
 [[ $tag == 12-30-37 ]] && nonzero=0
 "$build/replay" "seeds/smallchar-5-$tag.log" "$nonzero" < "$layout"
done
