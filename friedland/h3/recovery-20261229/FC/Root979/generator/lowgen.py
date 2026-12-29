from pathlib import Path
from collections import defaultdict
e=[tuple(map(int,q.split()[:3])) for q in open('late')]
with open("FC959.lean",'a') as f:
 print('\ndef extra : List (Nat × Nat × Nat) := '+str(e),file=f)
 print(Path('lowpart').read_text(),file=f)
H={};F=defaultdict(list)
for row in open('lrows'):
 a,b,t,*x=map(int,row.split()); assert max(x[1::2])<1024 and len(x)//2<128
 H[a,b]=t,len(x)//2,sum((z+(k<<10))<<(14*i) for i,(k,z) in enumerate(zip(x[::2],x[1::2])))
for row,y in zip(open('dpindex'),open('uindex')):
 a,x,n,m,count,file=row.split();a,x,n=int(a),int(x),int(n)
 ts=0;code=0
 for b in range(x,x+n):
  t,sz,u=H[a,b]
  ts=ts*1024+t;code=(code<<(7+14*sz))+(u<<7)+sz
 assert hex(ts)==y.split()[2]
 F['LO'+str(a)].append(f'theorem lo{a}_{x} : ∃ code, batchL {a} {x} {n} {hex(ts)} {m} code = true :=\n  ⟨{hex(code)},by decide +kernel⟩')
for tag,T in F.items():
 with open(tag+'.lean','w') as f:
  print('import FC959\nnamespace FCCheck\nset_option Elab.async false\nset_option maxHeartbeats 50000000\nset_option maxRecDepth 150000\nset_option exponentiation.threshold 32000000',file=f)
  print(*T,sep='\n',file=f)
  print('end FCCheck',file=f)
Path('llist').write_text('\n'.join(F)+'\n')
