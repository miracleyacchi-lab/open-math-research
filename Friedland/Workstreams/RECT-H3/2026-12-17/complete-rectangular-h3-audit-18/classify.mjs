// Usage: node classify.mjs path/to/pinned/lower34.mjs
import {readFileSync} from 'node:fs';
const code=readFileSync(process.argv[2],'utf8');
const data=JSON.parse(code.match(/^const data=(.*);$/m)[1]);
const seen=new Map();
function test(p,k,A,B,same){const v=[p,k,...A,...B,same];seen.set(JSON.stringify(v),v)}
function group(p,k,S){S.forEach((A,i)=>S.forEach((B,j)=>test(p,k,A,B,+(i===j))))}
for(const [a,k,n,H,l,r,u,v] of data.plain)group(a,k,[[n,H,1],[n,H,1],[l,r,0],[l,r,0],[u,v,0],[u,v,0]]);
for(const [a,k,H,l,r,u,v,S] of data.nested){const A=[k,H,k],T=[[l,r,0],[l,r,0],[u,v,0],[u,v,0]];for(const B of T){test(a,k,A,B,0);test(a,k,B,A,0)}group(a,k,T);if(S.length)group(k,k,S)}
for(const [a,...v] of data.blocks)group(a,v.length/2,Array.from({length:v.length/2},(_,i)=>[v[2*i],v[2*i+1],1]));
const counts={},cols={};
for(const v of seen.values()){
 const [p,k,n,H,s,m,G,t,same]=v;
 if(!s||same)continue;
 const N=p*n-H-s,B=p-k,C=n-s;
 const maxq=(j,hybrid)=>{let best=1;for(let q=2;q<=p-j;q++){
  const d=q-1,A=p-1-j,Z=Math.floor(A/d),l=A%d;
  const cap=C*B+Math.floor(C*A/d)+(d<=s?Math.floor(s*B/d):0);
  const M=Math.max(0,N-C*(B+Z)),h=Math.min(s,d),v1=Math.max(0,M-B);
  if(N<=cap||(hybrid&&h*v1+(d-h)*M<=C*l&&(h===0||v1<=C)&&(d===h||M<=C)))best=q;
 }return best};
 const cap0=(m-t)*maxq(0,false)+t*maxq(1,false),cap1=(m-t)*maxq(0,true)+t*maxq(1,true);
 const label=G<=cap0?'separate':G<=cap1?'hybrid only':'remaining';
 counts[label]=(counts[label]||0)+1;cols[label]=(cols[label]||0)+(k*n-H+s*(p-k-1))*G;
}
console.log(JSON.stringify({counts,cols},null,2));
