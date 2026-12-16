// Reproduce audit-04 from the pinned LOWER34 source, without executing that source.
// node replay.mjs /path/to/lower34.mjs [pairCount=150] [colCount=75]
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const bytes=readFileSync(process.argv[2]);
const blob=createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex');
if(blob!=='b9e152097085ec845fb25d348b1c62c8a8ae76d7')throw Error('Unexpected source blob '+blob);
const s=bytes.toString('utf8');
const data=JSON.parse(s.slice(s.indexOf('const data=')+11,s.indexOf(';\n',s.indexOf('const data='))));
const pairs=new Map(),cols=new Map();
const add=(p,k,A,B,eq)=>{let v=[p,k,...A,...B,eq];pairs.set(v.join(','),v)};
const group=(p,k,S)=>S.forEach((A,i)=>S.forEach((B,j)=>add(p,k,A,B,+(i===j))));
for(const [a,k,n,H,l,r,u,v] of data.plain)group(a,k,[[n,H,1],[n,H,1],[l,r,0],[l,r,0],[u,v,0],[u,v,0]]);
for(const [a,k,H,l,r,u,v,S] of data.nested){const A=[k,H,k],T=[[l,r,0],[l,r,0],[u,v,0],[u,v,0]];for(const B of T){add(a,k,A,B,0);add(a,k,B,A,0)}group(a,k,T);if(S.length)group(k,k,S)}
for(const [a,...v] of data.blocks){const k=v.length/2;group(a,k,Array.from({length:k},(_,i)=>[v[2*i],v[2*i+1],1]))}
for(const [a0,b0,E,k,flip,m,q] of data.columns){const [a,b]=flip?[b0,a0]:[a0,b0],H=E+k-(b-m)*q;const Q=Array.from({length:b},(_,i)=>!m?Math.floor((i+1)*(E+k)/b)-Math.floor(i*(E+k)/b):i<m?Math.floor((i+1)*H/m)-Math.floor(i*H/m):q);for(const z of new Set(Q.slice(m))){const j=Q.indexOf(z,m),v=[a,k,Q,j];cols.set(JSON.stringify(v),v)}}
const P=1009,mod=x=>(x%P+P)%P,seq=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const inv=Array(P).fill(0);inv[1]=1;for(let i=2;i<P;i++)inv[i]=P-(Math.floor(P/i)*inv[P%i])%P;
function ech(rows,n){const A=rows.map(x=>Float64Array.from(x));let piv=[];for(let j=0;j<n&&piv.length<A.length;j++){let h=piv.length,k=h;while(k<A.length&&mod(A[k][j])===0)k++;if(k===A.length)continue;[A[h],A[k]]=[A[k],A[h]];const R=A[h],v=inv[mod(R[j])];for(let l=j;l<n;l++)R[l]=mod(R[l])*v%P;for(let i=h+1;i<A.length;i++){const S=A[i],q=mod(S[j]);if(q)for(let l=j;l<n;l++)S[l]-=q*R[l]}piv.push(j)}return [A,piv]}
function ker(rows,n){const[A,piv]=ech(rows,n),F=[];for(let j=0;j<n;j++)if(!piv.includes(j)){const x=Array(n).fill(0);x[j]=1;for(let i=piv.length-1;i>=0;i--){let k=piv[i],v=0;for(let l=k+1;l<n;l++)v+=A[i][l]*x[l];x[k]=mod(-v)}F.push(x)}return F}
const rank=(rows,n)=>ech(rows,n)[1].length,tensor=(x,y)=>x.flatMap(u=>y.map(v=>u*v%P)),dot=(x,y)=>mod(x.reduce((v,z,i)=>v+z*y[i],0)),unit=(n,i)=>seq(n,j=>+(i===j));
function rng(seed){let z=seed>>>0;return ()=>{z^=z<<13;z^=z>>>17;z^=z<<5;return (z>>>0)%P}}
function pair(v,seed){const[p,k,n,H,s,m,G,t,same]=v,rnd=rng(seed),make=(w,h,u)=>seq(p*w-h-u,()=>[seq(p,rnd),seq(w,rnd)]),S=make(n,H,s),T=same?S:make(m,G,t),c=same?0:s;
 const A=S.map(([x,y])=>tensor(x,y)),B=T.map(([x,y])=>tensor(x,y));const AS=A.concat(seq(s,i=>unit(p*n,i*n+i))),BT=B.concat(seq(t,i=>unit(p*m,(c+i)*m+i)));
 if(rank(AS,p*n)!==p*n-H)return null;const F=ker(BT,p*m);if(F.length!==G)return null;
 const Q=A.length,out=[];for(let i=k;i<p;i++)for(let j=s;j<n;j++)out.push(A.map(x=>x[i*n+j]));const J=ker(out,Q),d=J.length;if(d!==k*n-H+s*(p-k-1))return null;
 const eq=[],add=(x,y)=>eq.push(tensor(x,y));if(!d)return [0,0,0];
 for(let l=0;l<Q;l++){const [x,y]=S[l],coef=J.map(row=>row[l]);for(let j=0;j<m;j++)add(coef,F.map(f=>dot(x,seq(p,i=>f[i*m+j]))));if(same)for(let i=0;i<p;i++)add(coef,F.map(f=>dot(y,f.slice(i*m,(i+1)*m))))}
 function priv(i,u,v){const co=J.map(row=>dot(row,A.map(f=>f[i*n+u])));for(let j=0;j<m;j++)add(co,F.map(f=>f[v*m+j]));if(c<=v&&v<c+t)for(let l=0;l<p;l++)if(l!==v)add(co,F.map(f=>f[l*m+v-c]))}
 for(let i=0;i<k;i++)for(let u=s;u<n;u++)priv(i,u,i);for(let j=0;j<s;j++)for(let i=k;i<p;i++)priv(i,j,j);
 return [d*G,eq.length,rank(eq,d*G)]}
function col(v,seed){const[a,k,Q,j]=v,b=Q.length,z=Q[j],rnd=rng(seed),X=Q.map(q=>seq(a-q,()=>seq(a,rnd))),F=ker(X[j],a),Y=seq(k,()=>seq(b,rnd)),K=ker(Y,b);if(F.length!==z||K.length!==b-k||rank(Y.map(x=>x.slice(0,k)),k)!==k)return null;
 const U=ker(Y.map((row,i)=>row.slice(0,k).concat(unit(k,i).map(t=>-t))),2*k);if(U.length!==k||U.some((x,i)=>x.slice(k).some((t,j)=>t!==+(i===j))))return null;
 const L=U.map(x=>x.slice(0,k).concat(seq(b-k,()=>0))),rows=[];X.forEach((xs,q)=>{if(q!==j)xs.forEach(x=>rows.push([q,x]))});
 const exterior=[];for(let i=k;i<a;i++)for(const v of K)exterior.push(rows.map(([q,x])=>mod(x[i]*v[q])));const J=ker(exterior,rows.length),d=J.length;if(d!==rows.length-(a-k)*(b-k))return null;
 if(!d)return [0,0,0];const eq=[];
 rows.forEach(([q,x],h)=>eq.push(tensor(J.map(r=>r[h]),F.map(f=>dot(f,x)))));
 function test(i,v,h){let co=rows.map(([q,x])=>mod(x[i]*v[q]));eq.push(tensor(J.map(row=>dot(row,co)),F.map(f=>f[h])))}
 for(let i=0;i<k;i++)for(const v of K)test(i,v,i);for(let i=k;i<a;i++)for(let h=0;h<k;h++)test(i,L[h],h);
 return [z*d,eq.length,rank(eq,z*d)]}
function audit(kind,all,fn,count){if(count<0||count>all.length)throw Error('invalid count');const selected=Array.from({length:count},(_,i)=>Math.floor(i*all.length/count));const log=[];let total=0,max=0,retry=0;
 for(const i of selected){let v=all[i],ans,attempt;for(attempt=1;attempt<=4;attempt++){ans=fn(v,20261216+i*17+attempt);if(ans&&ans[0]===ans[2])break}if(attempt>4)throw Error(JSON.stringify({kind,failed:i,v,ans,completed:log.length}));total+=ans[0];max=Math.max(max,ans[0]);retry+=attempt-1;log.push([i,attempt,...ans])}
 console.log(JSON.stringify({kind,passed:log.length,total,max,retry,selection:'floor(i*N/count), i=0..count-1',log:log.map(x=>x.join(',')).join(';')}))}
if(pairs.size!==2343||cols.size!==639)throw Error('unexpected request counts');
console.log(JSON.stringify({catalog:[data.plain.length,data.nested.length,data.blocks.length,data.columns.length],pairs:pairs.size,cols:cols.size}));
audit('pair',[...pairs.values()],pair,Number(process.argv[3]??150));audit('col',[...cols.values()],col,Number(process.argv[4]??75));
