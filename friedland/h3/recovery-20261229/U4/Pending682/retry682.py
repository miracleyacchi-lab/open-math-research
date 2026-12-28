"""Run the two PENDING checks from a verified merged Limit680 installation."""
from pathlib import Path
import subprocess,sys,tempfile,os
if len(sys.argv)!=4:
    raise SystemExit("python3 retry682.py /merged-through-Limit680 /prior-inputs /new-output")
here=Path(__file__).resolve().parent
root,inputs,out=(Path(s).resolve() for s in sys.argv[1:])
assert (root/'SHA256SUMS680').exists() and not out.exists()
for f in sorted(root.glob('SHA256SUMS*')):
    subprocess.run(['sha256sum','-c','--quiet',f.name],cwd=root,check=True)
src=(root/'replay680.sh').read_text()
k=src.index('delta=')
src=src[:k]+'delta="$INSTALLED_U4"\n'+src[src.index('\n',k)+1:]
src=src[:src.index('case "$mode" in')]+r'''
ulimit -s 262144 || true
python3 - "$upper/replay" > inputpaths681 <<'INPUTS'
from pathlib import Path
import sys,csv,hashlib
d=Path(sys.argv[1])
rows=list(csv.DictReader((d/'REPLAY_INPUT.tsv').open(),delimiter='\t'))
assert len(rows)==len({r['module'] for r in rows})==97
for r in rows:
    p=d/'objects'/(r['module']+'.olean')
    with p.open('rb') as f: assert hashlib.file_digest(f,'sha256').hexdigest()==r['SHA256']
    print(r['module'],p,sep='\t')
INPUTS
cp "$PENDING_U4/Verify681.lean" "$PENDING_U4/Middle682.lean" .
lean --load-dynlib="$root/runtime/n.so" -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false --run Verify681.lean inputpaths681 2>&1 | tee Check681.log
python3 - "$delta/official/Check668.log" <<'CHECK'
from pathlib import Path
import sys
def records(path):
    z=Path(path).read_text().splitlines()
    assert z[-1]=='completed'
    assert not any(p in l for l in z for p in ['error:','warning:','sorryAx','Lean.ofReduceBool','reference to check','uncaught exception'])
    return [l for l in z if l.startswith(('verified ','replayed root ','kernel verified ','type ','proof '))]
a,b=records(sys.argv[1]),records('Check681.log')
assert b[:-3]==a and b[-3]=='kernel verified RectangularH3.Upper.Link.actualAll681'
assert sum(l.startswith('verified ') for l in b)==1387
assert sum(l.startswith('kernel verified ') for l in b)==14
CHECK
lean --load-dynlib="$root/runtime/n.so" -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -o Middle682.olean Middle682.lean 2>&1 | tee Middle682.log
leanchecker -v Middle682 2>&1 | tee -a Middle682.log
grep -Fxq 'replaying Middle682' Middle682.log
if grep -Eq 'error:|warning:|sorryAx|Lean.ofReduceBool' Middle682.log;then exit 1;fi
sha256sum Verify681.lean Check681.log Middle682.lean Middle682.olean Middle682.log > retry682.PASS
'''
with tempfile.TemporaryDirectory() as tmp:
    sh=Path(tmp)/'check.sh'
    sh.write_text(src)
    subprocess.run(['bash','-n',str(sh)],check=True)
    subprocess.run(['bash',str(sh),'width',str(inputs),str(out)],check=True,
        env=dict(os.environ,INSTALLED_U4=str(root),PENDING_U4=str(here)))
