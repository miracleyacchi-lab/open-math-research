import pathlib
H={};S={}
for row in open('hrows'):
 a,b,t,*x=map(int,row.split())
 u=sum((y+(j<<15))<<(20*i) for i,(y,j) in enumerate(zip(x[::3],x[1::3])))
 assert max(x[::3])<2**15 and max(x[1::3])<32 and len(x)//3<32
 H[a,b]=t,len(x)//3,u
F={}
for row in open('dpindex'):
 a,x,n,m,count,file=row.split()
 a,x,n=int(a),int(x),int(n)
 ts=0;code=0
 for b in range(x,x+n):
  t,sz,u=H[a,b]
  ts=ts*1024+t;code=(code<<(5+20*sz))+(u<<5)+sz
 S[a,x]=ts
 tag='UP'+str(a)
 F.setdefault(tag,[]).append(f'theorem up{a}_{x} : ∃ code, batchU {a} {x} {n} {hex(ts)} code = true :=\n  ⟨{hex(code)},by decide +kernel⟩')
for tag,T in F.items():
 with open(tag+'.lean','w') as f:
  print('import FC956\nnamespace FCCheck\nset_option Elab.async false\nset_option maxHeartbeats 50000000\nset_option maxRecDepth 150000\nset_option exponentiation.threshold 32000000',file=f)
  print(*T,sep='\n',file=f)
  print('end FCCheck',file=f)
pathlib.Path('ulist').write_text('\n'.join(F)+'\n')
pathlib.Path('uindex').write_text(''.join(f'{a} {x} {hex(ts)}\n' for (a,x),ts in S.items()))
