set -eu
cd /workspace/scratch/2ad3bf610b58
R=$PWD;base="$R/restored-h3-1227";work="$R/u4-1227"
parent="$(cat "$R/h3-recovery-1227/u5-port-join/official-two-true-fifth-ports-custody/official92ac2797-physical-full-path.txt")"
P="${parent%%:*}"/ActualH3AfterFiniteUpperAndFifthEntireMiddle500EntireLow192AndAllActualFourAndPairBanksDec27.olean
test "$(sha256sum "$P"|cut -d' ' -f1)" = 92ac2797697ff98fa7433313be72be4dfbf52f721d6ef3b21403c99afa1d2aa4
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$work/u4-bank89-cold/objects:$parent"
cd "$work/selected"
exec 9>>"$base/lean.lock";flock -x 9
while ! awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo;do flock -u 9;sleep 2;flock -x 9;done
m=ActualH3AfterFiniteUpperAndBothFifthEndBanksAndFourthAnyOwnerBank89Dec27
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean"; } >"$work/logs/actual-bank89-root.strict.log" 2>&1
export LEAN_PATH="$work/selected:$LEAN_PATH"
{ time timeout 150 leanchecker -v "$m"; } >"$work/logs/actual-bank89-root.K.log" 2>&1
sha256sum "$m.lean" "$m.olean" >>"$work/logs/actual-bank89-root.K.log"
