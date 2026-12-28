from pathlib import Path
import csv,hashlib,json
w=Path(__file__).resolve().parents[2];d=Path(__file__).resolve().parent;src=w/'h3-recovery-1227/u5-port-join/source38/PaperPackage38';j81=src/'references/J81.tsv';inputs=list(csv.DictReader(j81.open(),delimiter='\t'));assert len(inputs)==81
H=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();nat=lambda q:max(0,q)
def feasible(a,b,E,j):
 d=(E+j)//b+1;x=(E+j)%b;y=nat(b-x-1);n=j*d*nat(a-j-1)
 def h(q):
  V=min(nat(a-d),nat(a-(1+nat(j+1-q)*nat(d-1))));P=min(V,q,j);U=min(V,nat(a-j-1));return (P,U,min(V,P+U))
 A=[x*i+y*t for i,t in zip(h(d),h(nat(d-1)))];return 2<=d<=a and 1+nat(j+1-d)*nat(d-1)<=a and (not y or 1+nat(j+1-nat(d-1))*nat(d-1)<=a)and all(v<=z for v,z in zip((j*j,n,j*j+n),A))
sets=[];stat={};sources={f.name:H(f) for f in [j81,src/'Joint35.lean',src/'Arithmetic89.lean',src/'R30Graph.lean',src/'R31Full.lean',src/'U2Clipped29.lean',src/'U2Convex29.lean']}
for row in inputs:
 a,b,c,r=[int(row[k])for k in ['a','b','c','r']];E=a*b-r;l=a+b-2;out=[]
 for j in (5,6,7):
  k=j+1
  tests=[a<=b<=r<=a*b,c<=r,c*E<=r*l,k<=a,2*j<=b,l<c,l<=E,E+k+1<=r,E<=k*(l-k+1),feasible(a,b,E,j)]
  if all(tests):out.append(j)
 sets.append(dict(a=a,b=b,c=c,r=r,j=out));stat[bool(out)]=1+stat.get(bool(out),0)
(d/'actual81-original-necessary-gates-at-the-unrounded-Bank-35-first-supplier-only.json').write_text(json.dumps(dict(pins=sources,passes=sum(bool(u['j'])for u in sets),true_rows=len(sets),cases=sets,mathematical_status='noncertifying arithmetic rejection of this method only; no scope-nonhit or Grid claimed, no old #66 repeated'),indent=2)+'\n'); print(stat,[u for u in sets if u['j']][:8])
