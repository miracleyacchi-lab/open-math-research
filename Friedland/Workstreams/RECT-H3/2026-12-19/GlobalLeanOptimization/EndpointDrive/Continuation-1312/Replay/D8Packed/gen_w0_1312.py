from pathlib import Path
import sys,re
D=Path(__file__).parent; wpath,raw=map(Path,sys.argv[1:])
words=[int(x,16) for x in re.findall(r'0x[0-9a-f]+',wpath.read_text())]
assert len(words)==494
pm=lambda t:pow(48271,t,2147483647)%1009
t=375
ys=[1]+[pm(t*49+12+j) for j in range(1,38)]
xs=[1]+[pm(t*49+j) for j in range(1,13)]
S=raw.read_text().replace('436','375').replace('21364',str(t*49))
S=S[:S.index('theorem terminal_weights_actual')]+'#print axioms y375_actual\nend RectangularH3.LowDeficit.BAND.D8Terminal\n'
for v,d in [('x',xs),('y',ys)]:
 S=re.sub(rf'(private def {v}Data : Array ℕ := #\[)[^\]]+',lambda m:m[1]+','.join(map(str,d)),S)
(D/'D8W0Raw1312.lean').write_text(S)
ww=words[38:76]
dot=[sum(y*((w>>(32*k))&1023) for y,w in zip(ys,ww)) for k in range(57)]
R=[v%1009 for v in dot]; Q=[v//1009 for v in dot]
C=(D/'D8TerminalLocalCheck1.lean').read_text()
a=C.index('def l1'); C=C[a:].replace('lit1','litW0').replace('l1','lW0').replace('r1','rW0').replace('q1','qW0')
C=C.replace('theorem litW0_mask (s : Fin 38) : litW0 s &&& bandWideMask1139 57 = litW0 s := by\n  fin_cases s <;> decide +kernel\n','').replace('#print axioms litW0_mask\n','')
for v,d in [('l',ys),('r',R),('q',Q)]:
 C=re.sub(rf'(def {v}W0 [^\n]+:= \(#\[)[^\]]+',lambda m:m[1]+','.join(map(str,d)),C)
C='''import D8TerminalLocalCheck1
import PackedMatMul1312

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
namespace RectangularH3.LowDeficit.BAND.D8Terminal
open RectangularH3.Packet.G29Packed
open scoped BigOperators
private abbrev base : Nat := 2^32
private abbrev litW0 := lit1
'''+C
(D/'D8W0Check1312.lean').write_text(C)
