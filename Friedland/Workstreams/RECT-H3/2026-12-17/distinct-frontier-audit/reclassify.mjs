// Based on the immutable audit-19 classify.mjs (70d429786615c9bb1b88f882c7bf78407f3e3e89).
// node reclassify.mjs /path/to/pinned/lower34.mjs
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const raw=readFileSync(process.argv[2]);
if(createHash('sha256').update(raw).digest('hex')!=='dfd42348a16a33afc6cba03fa8c46c9321901154a0e9e23df16439bd556a2a84')throw Error('wrong fixed lower34.mjs');
const data=JSON.parse(raw.toString('utf8').match(/^const data=(.*);$/m)[1]);
const seen=new Map();
const test=(p,k,A,B,same)=>{const v=[p,k,...A,...B,same];seen.set(JSON.stringify(v),v)};
const group=(p,k,S)=>S.forEach((A,i)=>S.forEach((B,j)=>test(p,k,A,B,+(i===j))));
for(const [a,k,n,H,l,r,u,v] of data.plain)group(a,k,[[n,H,1],[n,H,1],[l,r,0],[l,r,0],[u,v,0],[u,v,0]]);
for(const [a,k,H,l,r,u,v,S] of data.nested){const A=[k,H,k],T=[[l,r,0],[l,r,0],[u,v,0],[u,v,0]];for(const B of T){test(a,k,A,B,0);test(a,k,B,A,0)}group(a,k,T);if(S.length)group(k,k,S)}
for(const [a,...v] of data.blocks)group(a,v.length/2,Array.from({length:v.length/2},(_,i)=>[v[2*i],v[2*i+1],1]));
function pass(p,k,n,H,s,q,j,boost){if(q<=1)return true;const N=p*n-H-s,B=p-k+(boost?j:0),C=n-s,d=q-1,A=p-1-j,Z=Math.floor(A/d),l=A%d,origB=p-k;const cap=C*B+Math.floor(C*A/d)+(d<=s?Math.floor(s*origB/d):0);const M=Math.max(0,N-C*(B+Z)),h=Math.min(s,d),v=Math.max(0,M-origB);return N<=cap||h*v+(d-h)*M<=C*l&&(!h||v<=C)&&(d===h||M<=C)}
const maxq=(p,k,n,H,s,j,boost)=>{let best=1;for(let q=2;q<=p-j;q++)if(pass(p,k,n,H,s,q,j,boost))best=q;return best};
const count={},cols={},examples={};
function add(label,v){const [p,k,n,H,s,m,G,t]=v;count[label]=(count[label]??0)+1;cols[label]=(cols[label]??0)+(k*n-H+s*(p-k-1))*G;if(!examples[label])examples[label]=v;}
let iterations=0, selfRows=[];
function selfsplit(p,k,n,H,s){const qs=[];let found=null;function pairOK(i,j,qi,qj){if(qj<=1)return true;const si=i<s,sj=j<s,N=p-qi-Number(si);if(!N)return true;if(si)return qj===2&&N<=p-k;return N<=p-k+Number(sj)+Math.floor((p-1-Number(sj))/(qj-1));}
function rec(i,left){iterations++;if(i===n){if(left===0){found=qs.slice();return true}return false}const max=p-Number(i<s);if(left<0||left>(n-i)*p-Math.max(0,s-i))return false;const min=i>0&&((i<s)===(i-1<s))?qs[i-1]:0;for(let q=min;q<=Math.min(max,left);q++){let ok=true;for(let j=0;j<i;j++)if(!pairOK(i,j,q,qs[j])||!pairOK(j,i,qs[j],q)){ok=false;break}if(!ok)continue;qs.push(q);if(rec(i+1,left-q))return true;qs.pop()}return false}rec(0,H);return found;}

// Exact audit-20/22 classification and a direct distinct-group isolation gate.
let stats={};
let extraExamples=[];
let distinct=[];
function bump(k){stats[k]=(stats[k]??0)+1}
for(const v of seen.values()){
 const [p,k,n,H,s,m,G,t,same]=v;
 const N=p*n-H-s;
 if(same?selfsplit(p,k,n,H,s):G<=(m-t)*maxq(p,k,n,H,s,0,true)+t*maxq(p,k,n,H,s,1,true)) {bump("audit19");continue}
 const z=Math.max(0,G-(same?p+n-2:m));
 if(z===0){bump("audit20");continue}
 if(same){
  if(s!==1)throw Error("unexpected residual mark");
  const D=(k-1)*n-H;
  if(H<=2*(p+n-3)&&D<=0) bump("audit22_isolation");
  else if(H<=2*(p+n-3)&&D===1&&N>=Math.max(p,n))bump("audit22_dim1");
  else bump("audit22_explicit");
  continue;
 }
 bump("distinct");distinct.push(v);
 const base=(p-k+1)*(n-s);
 let h=0,l=0,ell=0; // h=isolated rows; l=isolated target columns among them; ell=extra isolated target columns
 if(N<=base){h=k;l=t}
 else {
   if(N<=base+p-k) h=s;
   if(N===base+1&&N>=p) ell=t;
 }
 const P=Math.max(0,p-h-1),M=Math.max(0,m-l-ell);
 // K loses exactly l+ell target marked products, and no other preselected product.
 if(N>0 && P*M<=p*m-G-l-ell){bump("new_distinct");extraExamples.push({v,N,h,l,ell})}
}
const key=v=>JSON.stringify([v[0],v[1],v[2],v[4],v[5],v[7]]);
const dominates=(w,v)=>key(w)===key(v)&&w[3]<=v[3]&&w[6]>=v[6];
const maximal=distinct.filter(v=>!distinct.some(w=>w!==v&&dominates(w,v)));
const cover=distinct.map(v=>({v,w:maximal.find(w=>dominates(w,v))}));
if(cover.some(c=>!c.w))throw Error("uncovered");
if(seen.size!==2343||stats.audit19!==1582||stats.audit20!==18||stats.audit22_isolation!==150||stats.audit22_dim1!==4||stats.audit22_explicit!==28||distinct.length!==561||maximal.length!==324)throw Error("catalog drift");
console.log(JSON.stringify({all:seen.size,stats,examples:extraExamples,frontier:maximal.length,groups:new Set(distinct.map(key)).size,cover},null,2));
