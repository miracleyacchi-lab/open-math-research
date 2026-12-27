set -eu
cd /workspace/scratch/2ad3bf610b58
R=$PWD; base="$R/restored-h3-1227";work="$R/u4-1227";D=$R/h3-recovery-1227/u5-port-join;C=$D/high500/official-u3/remote-verified/retest-cold;U=$R/u3-1227
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$work/quad-bridge-cold/objects:$work/external-upper-cold/objects:$C/cold-generated:$C/upstream-original:$C/upstream-high:$U/cold-any89:$U/cold-bank89:$U/cold-eleven89:$R/u4-1227/actual-fourth-cold/objects:$R/u2-restore-1227/cold-remote-verified-official-U1-and-U2/delta:$R/u1-1227/cold-official200:$D/library-high500-readback/separate:$D/library-562-readback/separate:$(cat $R/h3-recovery-1227/recovered-root-physical.path)"
cold="$work/actual-quad-root-cold"
cd "$cold"
sha256sum -c SHA256SUMS >"$work/logs/actual-quad-root-cold-members.log"
mkdir -p regenerated
cp sources/*.lean regenerated/
cd regenerated
test "$(sha256sum "$C/ActualH3OriginalFirstSecondThirdBankFourthSixMarkAndFifthShort500Dec27.olean"|cut -d' ' -f1)" = be7438e991c9adff62648d482c3fef9b77af14a8f1b0959903c686cbcb0821f5
exec 9>>"$base/lean.lock";flock -x 9
while ! awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo;do flock -u 9;sleep 2;flock -x 9;done
m=ActualH3AfterU3BankU5Short500AndFourthQuadraticUpperDec27
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean"; } >"$work/logs/actual-quad-root-cold.strict.log" 2>&1
test "$(sha256sum "$m.olean"|cut -d' ' -f1)" = 3087145c0d83b26fdda06261f4faa7610ad4f733f638180c5db72826049233a8
export LEAN_PATH="$PWD:$LEAN_PATH"
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true ../audit/Audit.lean; } >"$work/logs/actual-quad-root-cold.audit.log" 2>&1
{ time timeout 150 leanchecker -v "$m"; } >"$work/logs/actual-quad-root-cold.K.log" 2>&1
sha256sum "$m.lean" "$m.olean" >>"$work/logs/actual-quad-root-cold.K.log"
