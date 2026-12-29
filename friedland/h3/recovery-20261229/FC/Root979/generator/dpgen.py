from collections import defaultdict
from pathlib import Path
out=defaultdict(list)
for a,b,c,r,k,*v in [list(map(int,line.split())) for line in open('drows')]:
 i=c-(a+b-2)
 assert i<512 and 2<=k<64 and max(v)<2048 and len(v)==a and r==(a*b*c+a+b+c-3)//(a+b+c-2)
 out[a,b].append(i+(k<<9)+(sum(x<<(11*i) for i,x in enumerate(v))<<15))
allset=[];files=[]
for a in range(25,48):
 b=4*a
 while b<440:
  b0=b;md=0;n=0;seq=[]
  while b<440 and n<730:
   x=b;ms=0;data=0;m=0
   while b<440 and b-x<18 and m+len(out[a,b])<=118:
    row=out[a,b]
    ms=(ms<<512)+sum(1<<(v%512) for v in row)
    data=(data<<(9+532*len(row)))+len(row)+sum(v<<(9+532*i)for i,v in enumerate(row))
    b+=1;m+=len(row)
   seq.append((a,x,b-x,hex(ms),hex(data),m));n+=m
  file='DP%d_%d'%(a,b0)
  files.append((n,file))
  with open(file+'.lean','w') as f:
   print('import FC953\nnamespace FCCheck\nset_option Elab.async false\nset_option maxHeartbeats 50000000\nset_option maxRecDepth 150000\nset_option exponentiation.threshold 32000000',file=f)
   for A,x,w,ms,data,m in seq:
    print('theorem dx%d_%d : ∃ data, series %d %d %d %s data = true :=\n  ⟨%s,by decide +kernel⟩'%(a,x,a,x,w,ms,data),file=f)
    allset.append((A,x,w,ms,m,file))
   print('end FCCheck',file=f)
Path('dpindex').write_text(''.join(' '.join(map(str,row))+'\n' for row in allset))
print(len(files),len(allset),sum(n for n,k in files))
Path('dplist').write_text(''.join(k+'\n'for n,k in files))
