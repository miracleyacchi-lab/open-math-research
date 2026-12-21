from pathlib import Path
import re,sys
D=Path(__file__).parent; trace=Path(sys.argv[1]); archive=Path(sys.argv[2])
s=None
for ln in trace.open():
 if ln.startswith('kernel '): s=ln.strip()[7:]
 if s=='slice 0' and ln.startswith('mat basis '):
  _,_,m,n,*items=ln.split(); assert (m,n)==('57','8')
  vals=list(map(int,items)); assert len(vals)==456
 if s=='window 0' and ln.startswith('mat input '):
  _,_,m,n,*items=ln.split(); assert (m,n)==('49','56')
  res=list(map(int,items))[:8]; break
word = sum(x<<(10*i) for i,x in enumerate(vals))
src=archive.read_text().split('def archiveFreshWords1248',1)[1]
first=int(re.search(r'0x[0-9a-f]+',src)[0],16)
assert word==first
ct=list(map(int,re.search(r'def rW0 .*?#\[([0-9,]+)',(D/'D8W0Check1312.lean').read_text())[1].split(',')))
wt=1+pow(48271,437*49+1,2147483647)%1008
p=[wt*sum(ct[i]*vals[8*i+j] for i in range(57)) for j in range(8)]
assert [x%1009 for x in p]==res
T=(D/'D8W0Fresh1312.template').read_text()
for k,v in [('word',hex(word)),('weight',str(wt)),('res',','.join(map(str,res))),('quot',','.join(str(x//1009) for x in p))]:
 T=T.replace('@'+k+'@',v)
assert '@' not in T
(D/'D8W0Fresh1312.lean').write_text(T)
p=D/'D8W0Raw1312.lean'
s=p.read_text()
header=s[:s.index('private abbrev d8 :=')]
body=f'''theorem w0_slice0_weight1312 :
    case3aD8WindowWeight1104 (0 : Fin 62) (0 : Fin 375) = ({wt} : ZMod 1009) := by
  rw [case3aD8WindowWeight1104, if_pos (by decide)]
  unfold EndpointInput.bandWeight EndpointInput.draw
  rw [← pmFast_read]
  decide +kernel

#print axioms w0_slice0_weight1312
end RectangularH3.LowDeficit.BAND.D8Terminal
'''
(D/'D8W0Weight1312.lean').write_text(header+body)
