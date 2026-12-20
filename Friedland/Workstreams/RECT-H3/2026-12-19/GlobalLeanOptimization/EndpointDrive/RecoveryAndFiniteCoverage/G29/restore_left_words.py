"""Stage exact archived G29 physical sources and split only missing row checks.
No Lean is invoked. Source restoration is not receipt restoration."""
from pathlib import Path
from sys import argv
from hashlib import sha256
import tarfile

drive,out=map(Path,argv[1:3])
out.mkdir(parents=True,exist_ok=True)
if any(out.iterdir()): raise FileExistsError(out)
p=drive/'ImplementationFirstFullQueues/Draft/G29-Physical-Small4.tar.gz'
with tarfile.open(p,'r:gz') as t:
    for m in t.getmembers():
        if not m.isfile(): continue
        n=Path(m.name).name
        if not n.endswith('.lean'): continue
        o=out/n
        assert not o.exists(), n
        o.write_bytes(t.extractfile(m).read())
for path in (drive/'EndpointImplementationSprint/Draft',drive/'ActualFrontAndCoverage/G29'):
    for q in sorted(path.glob('G29*.lean')):
        (out/q.name).write_bytes(q.read_bytes())
ns="RectangularH3.External.G29.Small01.Bank0"
for k in range(1,17):
    start=k*64
    count=min(64,1041-start)
    a=min(32,count); b=count-a
    tail=f'\n  checked_word_range_join {start} {a} {b} wordSplitA{k} wordSplitB{k}' if b else f'\n  wordSplitA{k}'
    second=(f'''theorem wordSplitB{k} : checkWordRange {start+a} {b} = true :=
  (checkPortable_eq _ _).symm.trans (by decide +kernel)
''' if b else '')
    target=out/f'G29Small01Words0Receipt{k}.lean'
    target.write_text(f'''import G29Small01Words0RangeJoin
namespace {ns}
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordSplitA{k} : checkWordRange {start} {a} = true :=
  (checkPortable_eq _ _).symm.trans (by decide +kernel)
{second}
theorem wordReceipt{k} : checkWordRange {start} {count} = true :={tail}
#print axioms wordReceipt{k}
end
end RectangularH3.External.G29.Small01.Bank0
''')
receipt0=out/'G29Small01Words0Receipt0.lean'
assert receipt0.read_bytes()==(drive/'ActualFrontAndCoverage/G29'/receipt0.name).read_bytes()
print('source modules staged',len(list(out.glob('*.lean'))))
print('receipt0 archived SHA-256',sha256(receipt0.read_bytes()).hexdigest())
print('receipt1 source reconstructed (observed 64–127 PASS was not recovered from the old environment).')
print('receipts2–16 are remaining rows 128–1040.')
