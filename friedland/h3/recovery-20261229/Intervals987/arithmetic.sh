#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
envbase=$(cd "${1:?Lean 65 environment}" && pwd)
fc="$here"
work=${2:?new work directory}
mkdir "$work"
work=$(cd "$work" && pwd)
(cd "$here";sha256sum -c --quiet SHA256SUMS)
cd "$envbase";source ./env65.sh
cd "$work"
ulimit -s 262144
export LEAN_PATH="$work:$LEAN_PATH"
opts=(--load-dynlib="$envbase/runtime/n.so" -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
cp "$fc/logic/FC954.lean" .
cp "$here"/analysis/{Audit985.lean,levels.cpp,count985.cpp,build987.py} .
cp "$here"/logic/{Cert987,Scalar982}.lean .
g++ -std=c++17 -O3 -Wall -Wextra -Werror count985.cpp -o count985
./count985 >nums985 2>census
echo 'df5e4a805d85231dc1eb4673b8d77ff121637cbb98180c80d9d6c14b0239f22d  nums985'|sha256sum -c -
g++ -std=c++17 -O3 -Wall -Wextra -Werror levels.cpp -o levels
./levels >intervals.tsv 2>levels.summary
cmp "$here/analysis/intervals.tsv" intervals.tsv
python3 build987.py
for f in Pack987_*.lean All987.lean;do cmp "$here/logic/$f" "$f";done
for m in FC954 Cert987 Pack987_13 Pack987_25 Pack987_31 Pack987_36 Pack987_40 Pack987_44 All987 Scalar982;do
 lean "${opts[@]}" -o "$m.olean" "$m.lean" >"$m.log" 2>&1
 leanchecker -v "$m" >"$m.kernel" 2>&1
 grep -Fx "replaying $m" "$m.kernel"
 ! grep -Eq 'sorryAx|Lean.ofReduceBool|Lean.ofReduceNat|Lean.trustCompiler|error:|warning:' "$m.log" "$m.kernel" || exit 2
done
lean "${opts[@]}" --run Audit985.lean nums985
