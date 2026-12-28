from pathlib import Path as P
import json,csv,ast,re,hashlib
D=P(__file__).resolve().parent;W=D.parents[1];p=W/'h3-recovery-1227/u5-port-join/source38/PaperPackage38/references';orig={tuple(int(f[k])for k in ['a','b','c','r'])for f in csv.DictReader((p/'J81.tsv').open(),delimiter='\t')};old=set(ast.literal_eval(re.search(r'def Verified : List Quad := (\[.*?\])',(p/'JDirect.lean').read_text())[1]));out=[]
for a,b,c,r,H,N,n,s,k,w in [(20,20,47,222,34,13,4,5,4,6),(23,24,54,302,32,22,5,6,5,10)]:
 t=[]
 for h in range(H):
  if r==222:
   u=h%13 if h<26 else 2*(h-26) if h<31 else h-21;v=h%13 if h<26 else 2*(h-26)+1 if h<31 else h-21;x=3 if 26<=h<31 else 0
  else:
   u=h if h<20 else 20+(h-20)//2 if h<24 else 4+2*(h-24);v=h if h<20 else h-20 if h<24 else 5+2*(h-24);x=0 if h<20 else 7 if h<24 else 5
  assert 0<=u<N and 0<=v<N and 0<=x<=w;t.append((u,v,x))
 assert H+N==c and H*s+N*n==r and 2<=min(H,N)and n<=s and a<=b and 2*s<=a and k<=s and w==k*(k-1)//2 and (a-s)*(b-s)<=r-s+max(0,s*(s-1)-2*w);assert (a,b,c,r)in(orig-old)
 l=[]
 for j in range(N):
  width=2*n+sum(k for u,v,x in t if u==j or v==j);credit=sum(2*x*(j==u)+2*(w-x)*(j==v)for u,v,x in t);assert width<=a and (a-n)*(b-n)<=r-n+n*(n-1)+credit;l.append({'i':j,'width':width,'max_a':a,'credit':credit,'debt':(a-n)*(b-n)-(r-n+n*(n-1))})
 out.append({'point':[a,b,c,r],'axes':{'countHeavy':H,'countLight':N,'markLight':n,'markHeavy':s,'grade':k,'availableHalfCash':w},'native_rows':t,'receipt_light':l})
(D/'original-J81-physical-two-bill-witnesses-at-all-66-donors-and-35-receivers.json').write_text(json.dumps(out,indent=2)+'\n');print(len(out),sum(len(z['native_rows'])for z in out),sum(len(z['receipt_light'])for z in out))
