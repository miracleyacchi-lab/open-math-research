function audit(){
let seed=105220261204n;
const rnd=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number((seed>>7n)%BigInt(n))};
const sum=a=>a.reduce((s,x)=>s+x,0n),prod=a=>a.reduce((s,x)=>s*x,1n),abs=x=>x<0n?-x:x,pow=(b,n)=>BigInt(b)**BigInt(n),mod=(a,n)=>(a%n+n)%n,ck=(ok,m)=>{if(!ok)throw Error(m)};
const c={syntheticTrees:0,idealEnumeration:0,rangeChecks:0,subtreeRounding:0,pathLifts:0,scaleChecks:0,polynomialChecks:0,determinants:0,valuationChecks:0,normChecks:0,localPrimeTrees:0,actualNonzero:0,actualFullZero:0,oldSelectedZero:0,irregularProfiles:0,aggregateChecks:0,alignedChecks:0};
function tree(pa,b,t,beta){
let N=pa.length,ch=Array.from({length:N},()=>[]),p=[],H=[],I=[];
for(let i=1;i<N;i++)ch[pa[i]].push(i);
b=b.map(BigInt);t=t.map(BigInt);beta=BigInt(beta);
for(let i=N-1;i>=0;i--){p[i]=pow(beta,b[i])*pow(7n-beta,t[i])*prod(ch[i].map(v=>p[v]))-1n;ck(p[i]>1n&&p[i]%2n===1n,"label");H[i]=b[i]+sum(ch[i].map(v=>H[v]));I[i]=1n+prod(ch[i].map(v=>I[v]))}
let selected=new Set(ch.filter(a=>a.length).map(a=>a[0])),paths=[];
for(let i=0;i<N;i++)if(!selected.has(i)){let a=[];for(let j=i;j!==undefined;j=ch[j][0])a.push(j);paths.push(a)}
ck(I[0]<=prod(paths.map(a=>BigInt(a.length+1))),"path count");
return {N,ch,p,H,I,paths,b,t,beta};
}
function range(f,n,q,j,enumerate=true){
let lo=[],hi=[],A=[],w=f.b.map((b,i)=>q*b-n*j[i]);
for(let i=f.N-1;i>=0;i--){
let a=w[i]+sum(f.ch[i].map(v=>lo[v])),b=w[i]+sum(f.ch[i].map(v=>hi[v]));
lo[i]=a<0n?a:0n;hi[i]=b>0n?b:0n;
if(enumerate){let s=[w[i]];for(let v of f.ch[i])s=s.flatMap(x=>A[v].map(y=>x+y));A[i]=[0n,...s];ck(BigInt(A[i].length)===f.I[i]&&A[i].reduce((x,y)=>x<y?x:y)===lo[i]&&A[i].reduce((x,y)=>x>y?x:y)===hi[i],"enumeration");c.idealEnumeration++}
}
c.rangeChecks++;return {min:lo[0],max:hi[0],D:hi[0]-lo[0],w};
}
function circular(f,m,k){
let j=Array(f.N).fill(0n),C=0n;
for(const path of f.paths){
let s=[0n];for(const i of path)s.push(s.at(-1)+f.b[i]);
let rs=s.map(x=>mod(k*x,m)),r=[...new Set(rs)].sort((a,b)=>a<b?-1:a>b?1:0),gap=-1n,start=0n;
for(let i=0;i<r.length;i++){let next=i+1<r.length?r[i+1]:r[0]+m,g=next-r[i];if(g>gap){gap=g;start=mod(next,m)}}
const lift=x=>x<start?x+m:x,base=lift(0n),z=rs.map(x=>lift(x)-base),width=m-gap,J=s.map((x,i)=>(k*x-z[i])/m);
ck(z[0]===0n&&z.reduce((a,b)=>a>b?a:b)-z.reduce((a,b)=>a<b?a:b)===width,"arc");
for(let i=0;i<path.length;i++){ck((k*s[i]-z[i])%m===0n&&J[i+1]>=J[i],"increments");j[path[i]]=J[i+1]-J[i]}
C+=width;c.pathLifts++;
}
return {j,C};
}
function mul(a,b){let d=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let k=0;k<b.length;k++)d[i+k]+=a[i]*b[k];return d}
function polynomial(f,j){
let P=[],J=[];
for(let i=f.N-1;i>=0;i--){J[i]=j[i]+sum(f.ch[i].map(v=>J[v]));let a=[pow(f.beta,f.b[i])*pow(7n-f.beta,f.t[i])];for(let v of f.ch[i])a=mul(a,P[v]);while(a.length<=Number(J[i]))a.push(0n);a[Number(J[i])]-=1n;P[i]=a;ck(sum(a)===f.p[i]&&a[Number(J[i])]%2n!==0n,"poly");c.polynomialChecks++}
return {P:P[0],J:J[0]};
}
function det(A){
A=A.map(r=>r.slice());let d=1n,s=1n,N=A.length;
for(let k=0;k<N-1;k++){let j=k;while(j<N&&A[j][k]===0n)j++;if(j===N)return 0n;if(j!==k){[A[j],A[k]]=[A[k],A[j]];s=-s}
let x=A[k][k];for(let i=k+1;i<N;i++)for(let j=k+1;j<N;j++){let y=A[i][j]*x-A[i][k]*A[k][j];ck(y%d===0n,"Bareiss");A[i][j]=y/d}for(let i=k+1;i<N;i++)A[i][k]=0n;d=x}
return s*A[N-1][N-1];
}
function resultant(f,n,q,j,r,actual){
const {P,J}=polynomial(f,j),Q=Number(q),A=Array.from({length:Q},()=>Array(Q).fill(0n)),t=-pow(f.beta,n);
for(let i=0;i<Q;i++)for(let k=0;k<P.length;k++){let h=i+k;A[h%Q][i]+=P[k]*t**BigInt(Math.floor(h/Q))}
const R=abs(det(A)),m=n*J+r.min,M=n*J+r.max,F=pow(7n-f.beta,q*sum(f.t))*pow(f.I[0],q);
c.determinants++;ck(m>=0n&&R%pow(f.beta,m)===0n,"valuation");c.valuationChecks++;
ck(R<=pow(f.beta,M)*F&&R/pow(f.beta,m)<=pow(f.beta,r.D)*F,"norm");c.normChecks++;
if(f.beta===5n)ck(R%2n===1n,"five nonzero");
if(actual){ck((pow(f.beta,n)+1n)%f.p[0]===0n&&R%f.p[0]===0n,"source");if(R!==0n){ck(f.p[0]<=pow(f.beta,r.D)*F,"mass");c.actualNonzero++}else c.actualFullZero++}
return R;
}
function check(f,n,q,u,actual){
let a=circular(f,n,q),r=range(f,n,q,a.j);ck(r.D<=a.C,"path width");resultant(f,n,q,a.j,r,actual);
let sub=f.H.map(x=>q*x/n),j=sub.map((x,i)=>x-sum(f.ch[i].map(v=>sub[v]))),rem=f.H.map(x=>q*x%n),ma=[];
ck(j.every(x=>x>=0n),"floor");
for(let i=f.N-1;i>=0;i--){let a=sum(f.ch[i].map(v=>ma[v]));ma[i]=a>rem[i]?a:rem[i]}
let s=range(f,n,q,j);ck(s.D===ma[0]&&s.max===rem[0],"antichain");c.subtreeRounding++;
let m=circular(f,u,1n),qq=(2n*n+u)/(2n*u),eta=abs(qq*u-n),v=range(f,n,qq,m.j);
ck(qq>=1n&&2n*eta<=u&&sum(m.j)*u<=f.H[0]+m.C&&v.D*u<=qq*m.C*u+eta*(f.H[0]+m.C),"scale");c.scaleChecks++;
if(actual&&qq<=12n)resultant(f,n,qq,m.j,v,true);
}
for(let it=0;it<450;it++){
let beta=rnd(2)?2:5,N=1+rnd(9),pa=[-1],b=[],t=[];
for(let i=0;i<N;i++){if(i)pa.push(rnd(i));b.push(beta===2?1+rnd(8):rnd(9));t.push(beta===5?1+rnd(3):rnd(4));if(beta===2&&b[i]===1&&t[i]===0)b[i]=2;if(beta===5&&b[i]===0&&t[i]===1)t[i]=2}
let f=tree(pa,b,t,beta),n=f.H[0]+BigInt(1+rnd(20));check(f,n,BigInt(1+rnd(9)),1n+BigInt(rnd(Number(n))),false);c.syntheticTrees++;
}
function fac(x){let a=[];for(let d=2n;d*d<=x;d+=d===2n?1n:2n)while(x%d===0n){a.push(d);x/=d}if(x>1n)a.push(x);return a}
for(const beta of [2,5])for(let n=1;n<=(beta===2?23:11);n++){
let x=pow(beta,n)+1n;while(x%BigInt(7-beta)===0n)x/=BigInt(7-beta);
for(const p of new Set(fac(x))){
if(p===2n||p===5n)continue;
let pa=[],b=[],t=[],seen=new Set(),ok=true;
function add(v,par){if(v===2n||v===5n||seen.has(v.toString())){ok=false;return}seen.add(v.toString());let y=v+1n,h=0,w=0;while(y%BigInt(beta)===0n){y/=BigInt(beta);h++}while(y%BigInt(7-beta)===0n){y/=BigInt(7-beta);w++}let i=pa.length;pa.push(par);b.push(h);t.push(w);for(const r of fac(y))add(r,i)}
add(p,-1);if(!ok||pa.length>25)continue;let f=tree(pa,b,t,beta);if(prod(f.p.map(x=>x+1n))>=2n*prod(f.p))continue;
ck(f.p[0]===p,"actual root");c.localPrimeTrees++;
for(let q=1;q<=5;q++)check(f,BigInt(n),BigInt(q),BigInt(1+rnd(n)),true);
}}
const f=tree([-1,0],[1,3],[0,0],2),j=[1n,2n],r=range(f,6n,4n,j);
ck(resultant(f,6n,4n,j,r,true)===0n&&r.D===2n&&6n<=r.D+16n,"old zero");
ck(polynomial(f,j).P.map(String).join(",")==="16,0,-2,-1","old polynomial");c.oldSelectedZero++;
for(let it=0;it<300;it++){
let L=2*(20+rnd(80)),u=3n+BigInt(rnd(30)),n=u*BigInt(L),q=BigInt(L),h=[];
for(let i=0;i<L/2;i++){let s=rnd(2)?1n:-1n;h.push(u+s,u-s)}
let f={N:L,b:h,paths:[Array.from({length:L},(_,i)=>i)],ch:Array.from({length:L},(_,i)=>i+1<L?[i+1]:[]),I:Array.from({length:L},(_,i)=>BigInt(L-i+1))};
let a=circular(f,n,q),r=range(f,n,q,a.j,false);ck(a.C<=2n*q&&r.D===a.C,"oscillation");ck(sum(r.w.map(abs))>=BigInt(L)*q,"individual errors");c.irregularProfiles++;
}
for(let it=0;it<20000;it++){
let n=1n+BigInt(rnd(100000)),u=1n+BigInt(rnd(Number(n))),t=1n+BigInt(rnd(10)),B=1n+BigInt(rnd(1000)),C=BigInt(rnd(1000)),L=(n+2n*t-1n)/(2n*t),H=L+BigInt(rnd(2)),q=(2n*n+u)/(2n*u),eta=abs(q*u-n);
if(L*u<=q*(B+C)*u+eta*(H+C)){ck(u<=2n*t*(3n*B+4n*C+1n),"aggregate");c.aggregateChecks++;if(eta===0n){ck(u<=2n*t*(B+C),"aligned");c.alignedChecks++}}
}
return {status:"PASS",counts:c,scope:"Exact finite arithmetic controls. Synthetic words and local prime trees are not full H2 solutions. The selected-factor zero fallback is a symbolic theorem; the old selected zero is retained. Initial strict equality assertion for individual errors failed at tied circular cuts; corrected to the necessary lower bound."}
}
console.log(JSON.stringify(audit(),null,2));
