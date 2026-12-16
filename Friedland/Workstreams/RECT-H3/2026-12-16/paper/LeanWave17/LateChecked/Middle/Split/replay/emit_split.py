from pathlib import Path
from collections import defaultdict
import sys
ns='RectangularH3.Packet.Split'
tables=defaultdict(list)
files=sys.argv[1:] or ['planextra']
for file in files:
 for line in Path(file).read_text().splitlines():
  a,b,c,tr,*r=map(int,line.split())
  if tr==-1: continue
  f,q,s,w,*plan=r
  assert len(plan)==(a if tr==0 else b)
  assert 0<f<64 and 0<q<64 and 0<s<64
  z=tr+2*f+128*q+8192*s+524288*w+33554432*sum(x*262144**i for i,x in enumerate(plan))
  tables[a].append(a+32*b+4096*c+1048576*z)
for a,vals in [(0, sum(tables.values(),[]))]:
 out=['import MidSplitTest','',f'namespace {ns}','','set_option maxRecDepth 3600','set_option maxHeartbeats 4000000','']
 out.extend([f'def data{a} : List Nat := [',',\n'.join(f'  {z}' for z in vals)+']',''])
 out.extend([f'theorem verified{a} : data{a}.all packedOK = true := by decide +kernel',f'#print axioms verified{a}',f'end {ns}'])
 Path(f'MidSplitData.lean').write_text('\n'.join(out)+'\n')
 print(a,len(vals))
