// node classify.mjs /path/to/pinned/lower34.mjs
import {readFileSync} from 'node:fs';
const data=JSON.parse(readFileSync(process.argv[2],'utf8').match(/^const data=(.*);$/m)[1]);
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
for(const v of seen.values()){const [p,k,n,H,s,m,G,t,same]=v;if(same){let wit=selfsplit(p,k,n,H,s);if(wit){add('self new',v);selfRows.push({v,wit})}else add('self remaining',v);continue}const old=(m-t)*maxq(p,k,n,H,s,0,false)+t*maxq(p,k,n,H,s,1,false),now=(m-t)*maxq(p,k,n,H,s,0,true)+t*maxq(p,k,n,H,s,1,true);add(G<=old?'prior':G<=now?(s?'new marked':'new unmarked'):(s?'remain marked':'remain unmarked'),v)}
console.log(JSON.stringify({count,cols,examples,selfRows,iterations},null,2));
