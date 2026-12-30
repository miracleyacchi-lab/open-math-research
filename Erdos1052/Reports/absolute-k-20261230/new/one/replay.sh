#!/bin/sh
# Rebuild in a temporary directory. Compare every completed shard byte for byte.
set -eu
cd "$(dirname "$0")"
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
cxx=$(command -v g++)
"$cxx" -std=c++17 -O3 -Wall -Wextra gap.cpp -lgmpxx -lgmp -o "$w/gap"
"$cxx" -std=c++17 -O3 -Wall -Wextra -DSECOND gap.cpp -lgmpxx -lgmp -o "$w/test"
sed -e 's/k,X=9,10/k,X=8,10/' -e 's/1024/2048/g' one.py >"$w/other.py"

join_jobs() {
    rc=0
    for job in $jobs; do wait "$job" || rc=1; done
    if [ "$rc" != 0 ]; then exit 1; fi
}
for name in one ao; do
    if [ "$name" = one ]; then file=one.py; parts=4; else file="$w/other.py"; parts=3; fi
    jobs=
    for i in 0 1 2 3; do
        if [ "$i" -lt "$parts" ]; then
            (python3 -B "$file" "$i" "$parts" >"$w/$name$i.log" &&
                diff -u "$name$i.log" "$w/$name$i.log") &
            jobs="$jobs $!"
        fi
    done
    join_jobs
done
for name in test gap; do
    jobs=
    for i in 0 1 2 3 4 5; do
        (python3 -B check.py "$i" "$name" >"$w/$name$i.in" &&
            "$w/$name" <"$w/$name$i.in" >"$w/$name$i.log" &&
            diff -u "$name$i.log" "$w/$name$i.log") &
        jobs="$jobs $!"
    done
    join_jobs
    "$w/$name" <extra.in >"$w/$name-extra.log"
    diff -u "$name-extra.log" "$w/$name-extra.log"
done
python3 -B check.py >"$w/check.log"
diff -u check.log "$w/check.log"
echo "Verified both input partitions, both forest searches and the odd cofactors."
