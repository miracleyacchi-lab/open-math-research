#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
where=$(mktemp -d)
trap 'rm -f "$where/check" "$where/observed"; rmdir "$where"' EXIT
"${CXX:-g++}" -std=c++17 -Wall -Wextra -Werror -O3 Actual1015.cpp -o "$where/check"
"$where/check"|tee "$where/observed"
cmp records/actual1015.log "$where/observed"
