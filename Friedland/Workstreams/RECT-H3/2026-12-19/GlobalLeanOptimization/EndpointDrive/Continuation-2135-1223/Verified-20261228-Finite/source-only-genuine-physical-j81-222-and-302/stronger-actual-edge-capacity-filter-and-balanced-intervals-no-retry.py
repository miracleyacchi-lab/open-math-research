from pathlib import Path as P
import csv,ast,re,itertools,collections,json,hashlib
D=P(__file__).resolve().parent;W=D.parents[1];p=W/'h3-recovery-1227/u5-port-join/source38/PaperPackage38/references';old=set(ast.literal_eval(re.search(r'def Verified : List Quad := (\[.*?\])',(p/'JDirect.lean').read_text())[1]));earlier={(15,15,33,122),(14,19,36,143),(19,21,43,212),(22,23,48,267),(13,13,30,94),(16,17,37,148),(20,21,45,225),(24,25,53,318)};keep=[];NAT=lambda a,b:max(0,a-b)
def sol(a,b,c,r):
 for n in range(a//2+1):
  for s in range(max(1,n+1),a//2+1):
   H=max(0,r-c*n)//(s-n);N=c-H
   if H<2 or N<2 or H*s+N*n!=r:continue
   need=max(0,(a-n)*(b-n)-(r-n+n*(n-1))); lim=min(s*(s-1),max(0,r-s+s*(s-1)-(a-s)*(b-s)))//2
   for k in range(s+1):
    tri=k*(k-1)//2
    for w in sorted({tri}|(set(range(10,max(10,tri-2)))if k>=8 else set()),reverse=True):
     if 2*w>s*(s-1)or (a-s)*(b-s)>r-s+s*(s-1)-2*w or H*2*w<N*need:continue
     if k<=0 or w==0 or need==0:continue
     cut=(a-2*n)//k;halfneed=(need+1)//2; imin=(halfneed+w-1)//w
     if imin>cut or N*imin>2*H or H>N*cut or N*halfneed>H*w:continue
     slots=[]
     for j in range(N):slots += [j]*(((j+1)*H*w//N)-(j*H*w//N))
     hs=[]
     for i in range(H):
      seg=slots[i*w:i*w+w]; u=seg[0];v=seg[-1];
      if len(set(seg))>2:break
      hs.append((u,v,seg.count(u)if u!=v else 0))
     if len(hs)==H:
      deg=[sum(1 for u,v,x in hs if l in (u,v))for l in range(N)];cash=[sum(2*x*(l==u)+2*(w-x)*(l==v)for u,v,x in hs)for l in range(N)];
      if min(cash)>=need and max(deg)*k+2*n<=a:return {'function':'contiguous','n':n,'s':s,'H':H,'N':N,'k':k,'w':w,'edges_and_half_bills':hs,'demand':need,'actual_min':min(cash),'max_row':2*n+max(deg)*k}
     possible.setdefault((a,b,c,r),[]).append((n,s,H,N,k,w,cut,halfneed))
possible={}
for f in csv.DictReader((p/'J81.tsv').open(),delimiter='\t'):
 at=tuple(int(f[k])for k in ['a','b','c','r']);A,B,C,r=at
 if at in earlier or at in old:continue
 for a,b,c in dict.fromkeys(itertools.permutations([A,B,C])):
  if a>b or 2*r>c*a: continue
  h=sol(a,b,c,r)
  if h:keep.append(dict(point=at,orient=[a,b,c],**h));break
print(len(keep));print([(z['point'],z['orient'],z['function'])for z in keep]);(D/'physical-contiguous-positive-witnesses-unchecked.json').write_text(json.dumps(dict(results=keep,not_grid_or_genuine_credits_yet=True,old_true_nonhits_explicitly_skipped=True,prior_in_13_skipped=True,source_J81_sha256=hashlib.sha256((p/'J81.tsv').read_bytes()).hexdigest()),indent=2)+'\n')

print("possibly feasible graph",len(possible), list(possible.items())[:7]);
(D/"remaining-degree-and-price-candidates-only.json").write_text(json.dumps([[list(x),q]for x,q in possible.items()])+"\n")
