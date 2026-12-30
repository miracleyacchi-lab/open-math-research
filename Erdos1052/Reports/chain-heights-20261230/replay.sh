#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export tmp
python3 alternate.py > "$tmp/check.cpp"
g++ -std=c++17 -O3 -Wall -Wextra chains.cpp -lgmpxx -lgmp -o "$tmp/main"
g++ -std=c++17 -O3 -Wall -Wextra "$tmp/check.cpp" -lgmpxx -lgmp -o "$tmp/check"
for kind in main check; do
    export kind
    xargs -L1 -P "${JOBS:-2}" bash -c '
        job=$1
        shift
        "$tmp/$kind" "$@" > "$tmp/$kind-$job"
    ' _ < "$kind.args"
    while read -r key args; do
        echo "run $key $args"
        cat "$tmp/$kind-$key"
    done < "$kind.args" > "$tmp/$kind.log"
    diff -u "$kind.log" "$tmp/$kind.log"
done
python3 audit.py
