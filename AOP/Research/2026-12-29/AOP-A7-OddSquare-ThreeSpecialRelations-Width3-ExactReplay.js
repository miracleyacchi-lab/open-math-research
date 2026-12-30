/* GF1009 verifier for one fixed a=7, receiver width4, THREE standing zero relation witness.
   Raw integer lambda,mu,gamma,delta and free coordinates specify a rational solution,
   not independent lifted residue rows. Gaussian pivot choices mod p are all p-adic
   units; the same choices define actual rational coefficients. Matrix rank bounds
   over Q are proved in accompanying manuscript. */

const p=1009;
const mod=x=>((x%p)+p)%p;
function inv(x){x=mod(x);if(!x)throw Error("0");let y=1,n=p-2;while(n){if(n&1)y=mod(y*x);x=mod(x*x);n>>=1}return y}
function rref(M){let A=M.map(row=>row.map(mod)),r=0,pivs=[],det=1;let n=A[0].length;
 for(let c=0;c<n&&r<A.length;c++){let k=r;while(k<A.length&&!A[k][c])k++;if(k===A.length)continue;
 if(k!==r){[A[k],A[r]]=[A[r],A[k]];det=mod(-det)}
 let d=A[r][c];det=mod(det*d);let u=inv(d);for(let j=0;j<n;j++)A[r][j]=mod(A[r][j]*u);
 for(let i=0;i<A.length;i++)if(i!==r&&A[i][c]){let v=A[i][c];for(let j=0;j<n;j++)A[i][j]=mod(A[i][j]-v*A[r][j])}
 pivs.push(c);r++;
 }return {A,r,pivs,det}
}
function kernel(M){let R=rref(M),n=M[0].length,free=Array.from({length:n},(_,i)=>i).filter(i=>!R.pivs.includes(i));
 let W=Array.from({length:n},()=>Array(free.length).fill(0));
 for(let j=0;j<free.length;j++){W[free[j]][j]=1;for(let k=0;k<R.r;k++)W[R.pivs[k]][j]=mod(-R.A[k][free[j]])}
 return {W,piv:R.pivs,free,det:R.det}
}
function evalWitness(raw){const a=7,b=3,L=raw.lambda,M=raw.mu,rows=raw.rows,t=raw.t;
 function constraints(V){return rows.map((i,k)=>{let line=Array(a).fill(0);for(let j=0;j<a;j++)if(j!==i)line[j]=mod(t[k][j]*inv(V[j]-V[i]));line[i]=mod(-line.reduce((x,y)=>x+y,0));return line})}
 const LB=constraints(L),LC=constraints(M),B=kernel(LB),C=kernel(LC);
 if(B.piv.length!==2||C.piv.length!==2)throw Error('constraint rank'); B.W=B.W.map(x=>x.slice(0,3)); C.W=C.W.map(x=>x.slice(0,3));
 const cols=[],local=[];
 function diff(W,V,i,j,q){return mod((W[j][q]-W[i][q])*inv(V[j]-V[i]))}
 for(let i=0;i<a;i++){let others=Array.from({length:a},(_,j)=>j).filter(j=>j!==i),j0=others.pop(),block=[];
 for(let j of others){let col=Array(2*a*b).fill(0),lc=[];
 for(let q=0;q<b;q++){let v=mod(diff(B.W,L,i,j,q)-diff(B.W,L,i,j0,q));col[i*b+q]=v;lc.push(v)}
 for(let q=0;q<b;q++){let v=mod(diff(C.W,M,i,j,q)-diff(C.W,M,i,j0,q));col[a*b+i*b+q]=v;lc.push(v)}
 cols.push(col);block.push(lc)}
 local.push(rref(block).r)}
 for(const R of raw.receiver){for(let k=0;k<4;k++){let col=Array(2*a*b).fill(0);for(let i=0;i<a;i++)for(let q=0;q<b;q++){
 if(k<2)col[i*b+q]=mod(R.x[i]*R.y[q]*(k===1?M[i]:1));
 else col[a*b+i*b+q]=mod(R.x[i]*R.z[q]*(k===3?L[i]:1))
 }cols.push(col)}}
 let Mat=Array.from({length:2*a*b},(_,i)=>cols.map(v=>v[i])),full=rref(Mat);
 const pair=rows.map((i,k)=>{let Q=Array.from({length:b},()=>Array(b).fill(0));for(let q=0;q<b;q++)for(let l=0;l<b;l++)for(let j=0;j<a;j++)if(j!==i){let al=mod(t[k][j]*inv(L[j]-L[i])*inv(M[j]-M[i]));Q[q][l]=mod(Q[q][l]+al*(B.W[j][q]-B.W[i][q])*(C.W[j][l]-C.W[i][l]))}return Q});
 return {local,leakRank:local.reduce((x,y)=>x+y,0),fullRank:full.r,piv:full.pivs,det:full.det,B,C,pair};
}

function verify(raw){
 const a=7,L=raw.lambda,M=raw.mu,rows=raw.rows;
 if(raw.prime!==1009||rows.join()!=="0,1,2")throw Error("raw shape");
 const KB=kernel([Array(7).fill(1),M]);
 if(KB.piv.length!==2)throw Error("annihilator rank");
 const K=KB.W;
 function R(i,c){let b=Array(7).fill(0);for(let j=0;j<7;j++)if(j!==i)b[j]=mod((M[j]-M[i])*inv(L[j]-L[i])*c[j]);b[i]=mod(-b.reduce((x,y)=>x+y,0));return b}
 const cols=[];
 for(let l=0;l<2;l++)for(let q=0;q<5;q++){let c=K.map(v=>v[q]),X=R(2,c),Y=R(l,c),s=l===0?raw.gamma:raw.delta;cols.push(X.map((x,j)=>mod(x-s*Y[j])))}
 let Eq=Array.from({length:7},(_,i)=>cols.map(x=>x[i]));let S=kernel(Eq);
 if(S.free.length!==5||raw.free.length!==5)throw Error("exact rank5");
 const z=S.W.map(x=>mod(x.reduce((u,c,j)=>u+c*raw.free[j],0)));
 const c0=K.map(x=>mod(x.reduce((u,c,j)=>u+c*z[j],0))),c1=K.map(x=>mod(x.reduce((u,c,j)=>u+c*z[5+j],0))),c2=c0.map((x,j)=>mod(x+c1[j]));
 const t=[c0,c1,c2].map((c,i)=>c.map((v,j)=>j===i?0:mod((M[j]-M[i])*v)));
 if(t.some((c,i)=>mod(c.reduce((x,y)=>x+y,0))!==0||c.some((x,j)=>i!==j&&!x)))throw Error("relation support or sum");
 const receiver=raw.receiver.slice(0,3).map(v=>({x:v.x,y:v.y.slice(0,3),z:v.z.slice(0,3)})); const out=evalWitness({...raw,t,receiver});
 const pairRanks=out.pair.map(Q=>rref(Q).r);
 const actual={t,annPivot:KB.piv,relationPivot:S.piv,local:out.local,leakRank:out.leakRank,fullRank:out.fullRank,piv:out.piv,det:out.det,BPivot:out.B.piv,CPivot:out.C.piv,pairRanks};
 const exp={...raw.expected,fullRank:42,piv:[0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44],det:726,pairRanks:[3,3,3]}; if(JSON.stringify(actual)!==JSON.stringify(exp))throw Error("literal replay mismatch "+JSON.stringify(actual));
 return actual;
}
if(typeof require==="function"&&typeof process!=="undefined"&&process.argv[2]){
 const raw=JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"));console.log(JSON.stringify(verify(raw)));
}
