#!/usr/bin/env python3
"""Split existing exact checkpoint proof into separately compiled units.
Only module placement changes; each proposition and proof body is retained.
"""
from pathlib import Path
import re,sys,subprocess
here=Path(__file__).resolve().parent
dest=Path("ResearchVerification/Friedland/SquareH2")
stem="SimplifiedSubmission"
prefix="ResearchVerification.Friedland.SquareH2."
ns=prefix+"ChunkedJetCheck"
pilot=int(sys.argv[1])
chunk=int(sys.argv[2]) if len(sys.argv)>2 else 8
subprocess.run([sys.executable,str(here/"generate.py"),str(pilot),str(chunk)],check=True)
target=dest/(stem+"ChunkedJetCheck.lean")
text=target.read_text()
opts="set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
first=text.index("def state1 :")
cut=text.index(opts,first)
initial=text[:first]
state=text[first:cut]
proof=text[cut+len(opts):]
suffix=re.search(r"(?m)^theorem suffix\d+ :",proof)
assert suffix is not None
steps=proof[:suffix.start()]
tail=proof[suffix.start():]
state_matches=list(re.finditer(r"(?m)^def state(\d+) :",state))
step_matches=list(re.finditer(r"(?m)^theorem step(\d+) :",steps))
assert len(state_matches)==len(step_matches)>0
assert [int(x[1]) for x in state_matches]==list(range(1,len(state_matches)+1))
assert [int(x[1]) for x in step_matches]==list(range(len(step_matches)))
def imp(name):
    return "import "+prefix+stem+name+"\n"
header="namespace "+ns+"\nopen SparseReplay1009 SparseReplayChunks RestrictedDirectJet SparseJetUnits\n"
ending="\nend "+ns+"\n"
def write(name,s):
    p=dest/(stem+name+".lean")
    assert not p.exists(),p
    p.write_text(s)
    print("SPLIT_SOURCE",name,len(s.encode()),flush=True)
write("ChunkedJetBase",initial+ending)
for i,m in enumerate(state_matches):
    e=state_matches[i+1].start() if i+1<len(state_matches) else len(state)
    write("ChunkedJetState"+m[1],imp("ChunkedJetBase")+header+state[m.start():e]+ending)
names=[]
for i,m in enumerate(step_matches):
    e=step_matches[i+1].start() if i+1<len(step_matches) else len(steps)
    imports=imp("ChunkedJetBase")
    if i:imports+=imp("ChunkedJetState"+str(i))
    imports+=imp("ChunkedJetState"+str(i+1))
    name="ChunkedJetStep"+str(i)
    write(name,imports+header+opts+steps[m.start():e]+ending)
    names.append(prefix+stem+name)
# Every exact step theorem is reused. No state equality is weakened.
target.write_text("".join("import "+n+"\n" for n in names)+header+opts+tail)
manifest=here/"staged-steps.txt"
manifest.write_text("\n".join(names)+"\n")
print("SPLIT_PRODUCER_OK",pilot,len(names),"steps",flush=True)
