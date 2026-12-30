#!/bin/sh
# Run from this directory in the checked-out repository. No network needed.
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
check_program() {
    python3 -B "$1.py" > "$work/$1.log"
    cmp "$work/$1.log" "$1.log"
    printf '%s\n' "$1 verified"
}
if [ "$#" = 0 ]; then
    for cpp in forty_fast forty window; do
        g++ -std=c++17 -O3 "$cpp.cpp" -o "$work/$cpp"
    done
    for cpp in forty_fast forty; do
        "$work/$cpp" > "$work/$cpp.log"
        cmp "$work/$cpp.log" "$cpp.log"
        printf '%s\n' "$cpp verified"
    done
    for v in "32 3 3" "35 4 5" "38 6 9" "38 10 18"; do
        set -- $v
        "$work/window" "$@" > "$work/w$2.log"
        cmp "$work/w$2.log" "w$2.log"
        printf '%s\n' "w$2 verified"
    done
else
    [ "$#" = 1 ] && [ "$1" = --logs ] || exit 2
    echo "Reading saved C++ logs."
fi
for program in cover prefix forty_tail tail weights summary ordered; do
    check_program "$program"
done
