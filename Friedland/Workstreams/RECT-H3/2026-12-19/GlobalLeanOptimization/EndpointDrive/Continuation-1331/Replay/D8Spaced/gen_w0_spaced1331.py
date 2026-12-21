from pathlib import Path
import re,sys
D=Path(__file__).parent
s=''
for ln in Path(sys.argv[1]).open():
 if ln.startswith('kernel '): s=ln.strip()[7:]
 if s=='slice 1' and ln.startswith('mat basis '):
  _,_,m,n,*v=ln.split(); assert (m,n)==('57','8')
  v=list(map(int,v))
 if s=='window 0' and ln.startswith('mat input '): out=list(map(int,ln.split()[4:]))[8:16]; break
ct=list(map(int,re.search(r'def rW0 .*?#\[([0-9,]+)',(D/'D8W0Check1312.lean').read_text())[1].split(',')))
wt=1+pow(48271,437*49+2,2147483647)%1008
ans=[wt*sum(ct[k]*v[8*k+j] for k in range(57)) for j in range(8)]
assert [x%1009 for x in ans]==out
wd=hex(sum(x<<(10*i) for i,x in enumerate(v)))
S=(D/'D8W0Weight1312.lean').read_text().replace('w0_slice0_weight1312','w0_slice1_weight1331').replace('(0 : Fin 375) = (832',f'(1 : Fin 375) = ({wt}')
(D/'D8W0Weight1331.lean').write_text(S)
T=(D/'D8W0Spaced1331.template').read_text()
for k,d in [('word',wd),('weight',str(wt)),('rs',','.join(map(str,out))),('qs',','.join(str(x//1009) for x in ans))]: T=T.replace('@'+k+'@',d)
(D/'D8W0Spaced1331.lean').write_text(T)
