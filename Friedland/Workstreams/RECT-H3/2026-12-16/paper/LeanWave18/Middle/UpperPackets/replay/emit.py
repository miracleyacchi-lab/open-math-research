from pathlib import Path
from collections import Counter
import sys
codes={}
for src in ['uz','u2']:
 for line in Path(src).read_text().splitlines():
  a,b,c,tr,*r=map(int,line.split())
  if tr==-1: continue
  f,q,s,*plan=r
  assert len(plan)==(a if tr==0 else b)
  assert 0<f<64 and 0<q<64 and 0<s<64
  z=tr+2*f+128*q+8192*s+524288*sum(x*4096**i for i,x in enumerate(plan))
  assert a<32 and b<128 and c<512
  if (a,b,c) not in codes:codes[a,b,c]=a+32*b+4096*c+2097152*z
ns='RectangularH3.Packet.Upper'
rows=list(sorted(codes))
count=Counter()
with open('keys.tsv','w') as f:
 for a,b,c in rows:
  L=a+b-2; r=(a*b*c+L+c-1)//(L+c); E=a*b-r
  lo=max(2*L-5,(r-1)*L//(E+1)+1)
  assert lo<=c and E>3*b and c==r*L//E
  for j in range(lo,c+1):
   assert (a*b*j+L+j-1)//(L+j)==r
   print(a,b,j,r,c,file=f)
   count[34 if b<35 else 35]+=1
print('Endpoints:',len(rows),'triples:',count, sum(count.values()))
mods=[]
for i in range(0,len(rows),32):
 n=i//32; m='UpperPacketData'+str(n);mods.append(m)
 sel=rows[i:i+32]
 code=['import UpperPacketTest',f'namespace {ns}','set_option maxRecDepth 4096','set_option maxHeartbeats 4000000',f'def data{n} : List Nat := [',',\n'.join('  '+str(codes[x]) for x in sel),']',f'theorem good{n} : data{n}.all checked = true := by decide +kernel',f'#print axioms good{n}',f'end {ns}']
 Path(m+'.lean').write_text('\n'.join(code)+'\n')
Path('order').write_text('\n'.join(['UpperPacketTest']+mods+['UpperPacketBridge','UpperPacketCoverage'])+'\n')
code=['import UpperPacketBridge']+['import '+m for m in mods]+[f'namespace {ns}','','def selected (a b c : ℕ) : Prop :=', '  '+' ∨\n  '.join(f'InInterval data{n} a b c' for n in range(len(mods))),'','theorem grid_selected {a b c : ℕ} (hs : Strict a b c) (h : selected a b c) :','    GridSpan a b c (expected a b c) := by','  rcases h with '+'|'.join('h' for m in mods)]+[f'  · exact grid_interval hs good{n} h' for n in range(len(mods))]+['#print axioms grid_selected',f'end {ns}']
Path('UpperPacketCoverage.lean').write_text('\n'.join(code)+'\n')
