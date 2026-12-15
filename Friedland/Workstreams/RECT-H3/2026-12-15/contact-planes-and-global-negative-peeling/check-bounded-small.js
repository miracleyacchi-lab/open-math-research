const prime=1009;
const inv=[0,1];
for(let n=2;n<prime;n++)
    inv[n]=prime-(Math.floor(prime/n)*inv[prime%n])%prime;
function echelon(M) {
    const n=M[0].length, piv=[];
    for(let j=0;j<n && piv.length<M.length;j++) {
        const i=piv.length;
        let h=i;
        while(h<M.length && !M[h][j]) h++;
        if(h===M.length) continue;
        [M[h],M[i]]=[M[i],M[h]];
        const u=M[i], z=inv[u[j]];
        for(let l=j;l<n;l++) u[l]=u[l]*z%prime;
        for(h=i+1;h<M.length;h++) if(M[h][j]) {
            const v=M[h], q=prime-v[j];
            for(let l=j;l<n;l++) v[l]=(v[l]+q*u[l])%prime;
        }
        piv.push(j);
    }
    return piv;
}
function witness(a,b,c,r,seed,structured) {
    let state=seed;
    function rnd() {
        state^=state<<13; state^=state>>>17; state^=state<<5;
        return (state>>>0)%prime;
    }
    const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i));
    const vector=n=>arr(n,i=>i?rnd():1);
    const pts=arr(r,()=>[vector(a),vector(b),vector(c)]);
    if(structured){
      const g=(b-3)/2;
      for(let i=0;i<r-1;i++){
        const y=Array(b).fill(0);
        const j=Math.floor(i/a);
        if(j<g){y[2*j]=1;y[2*j+1]=rnd();}
        else {y[b-3]=1;y[b-2]=rnd();y[b-1]=rnd();}
        pts[i][1]=y;
      }
    }
    const M=pts.map(([x,y])=>x.flatMap(X=>y.map(Y=>X*Y%prime)));
    const piv=echelon(M);
    if(piv.length!==r) return false;
    const W=[];
    for(let j=0;j<a*b;j++) if(!piv.includes(j)) {
        const u=Array(a*b).fill(0); u[j]=1;
        for(let i=r-1;i>=0;i--) {
            let s=0;
            for(let l=piv[i]+1;l<a*b;l++) s+=M[i][l]*u[l];
            u[piv[i]]=(prime-s%prime)%prime;
        }
        W.push(u);
    }
    const J=[];
    for(const [x,y,z] of (structured?pts.slice(0,r-1):pts)) {
        const add=evalF=>{
            const v=W.map(F=>evalF(F)%prime);
            J.push(z.flatMap(Z=>v.map(V=>V*Z%prime)));
        };
        for(let i=1;i<a;i++)
            add(F=>y.reduce((s,Y,j)=>s+Y*F[i*b+j],0));
        for(let j=0;j<b;j++) if(j!==y.findIndex(q=>q!==0))
            add(F=>x.reduce((s,X,i)=>s+X*F[i*b+j],0));
    }
    return echelon(J).length===c*(a*b-r);
}



const LIMIT=7, all=new Map(), counts={};
for(let k=4;k<=LIMIT;k++){
 const K=k*(k+1)/2,S3=2*k+1;let count=0, set=new Set();
 for(let a=k+1;a<K;a++)for(let b=a;b<K-1;b++)for(let c=b+1;c<Math.min(a+b-2,K);c++){
  if(c>=(a-1)*(b-1))continue;
  const S=a+b,L=S-2,r=Math.ceil(a*b*c/(L+c));
  if(r>k*(L-k))continue;
  for(let ex=0;ex<=1;ex++)for(let d=c+1;d<=(ex?K:K-k+1);d++){
    const B3=K*(3*S-S3)-(ex?3*(K-k-1)*(S-2*k-2):0);
    const left=3*(k+3)*(2*k*r+Math.max(1,c*d-r*k));
    const right=(k+3)*(B3+(3*c-S3)*d)-d*(K-d);
    if(left>right)continue;
    const key=[a,b,c].join(",");
    set.add(key);all.set(key,[a,b,c,r]);count++;
  }
 }
 counts[k]={numericStrata:count,formats:set.size};
}
const list=[...all.values()].sort((u,v)=>u[0]*u[1]*u[2]-v[0]*v[1]*v[2]);
console.log(JSON.stringify({counts,union:list.length,maxTensorDimension:list.at(-1).slice(0,3).reduce((u,v)=>u*v,1)}));
let maxSeed=1;
for(const [a,b,c,r] of list){
 let seed=1;while(seed<=8&&!witness(a,b,c,r,seed,false))seed++;
 if(seed>8)throw Error(JSON.stringify({a,b,c,r,rankFailed:true}));
 maxSeed=Math.max(maxSeed,seed);console.log([a,b,c,r,seed].join(","));
}
console.log(JSON.stringify({verified:list.length,maxSeed,prime}));
