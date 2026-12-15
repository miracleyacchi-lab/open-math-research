// Literal finite-field tangent checker for the constructed factor schedules. No generic random third vectors.
const input=JSON.parse(require("node:fs").readFileSync(0,"utf8"));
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
function witness(a,b,c,r,seed,plan) {
    let state=seed;
    function rnd() {
        state^=state<<13; state^=state>>>17; state^=state<<5;
        return (state>>>0)%prime;
    }
    const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i));
    const vector=n=>arr(n,i=>i?rnd():1);
    const eps=3, pow=[1];
    for(let i=1;i<=a;i++)pow.push(pow[i-1]*eps%prime);
    const dirs=new Map(plan.schedule.map(([g,i,k])=>[g+","+i,k]));
    const pts=plan.sizes.flatMap((size,g)=>arr(size,i=>{
      const z=Array(c).fill(0);z[g]=1;
      const ks=dirs.get(g+","+i);if(ks!==undefined)for(const k of (Array.isArray(ks)?ks:[ks]))z[k]=pow[i+1];
      return [vector(a),vector(b),z];
    }));
    if(pts.length!==r)throw Error("owner counts");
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
    for(const [x,y,z] of pts) {
        const add=evalF=>{
            const v=W.map(F=>evalF(F)%prime);
            J.push(z.flatMap(Z=>v.map(V=>V*Z%prime)));
        };
        for(let i=1;i<a;i++)
            add(F=>y.reduce((s,Y,j)=>s+Y*F[i*b+j],0));
        for(let j=1;j<b;j++)
            add(F=>x.reduce((s,X,i)=>s+X*F[i*b+j],0));
    }
    return echelon(J).length===c*(a*b-r);
}


for(const p of input){
 const {a,b,c,R,t,delta,mode}=p;
 let seed=1;while(seed<=4&&!witness(a,b,c,R,seed,p))seed++;
 if(seed>4)throw Error(JSON.stringify({a,b,c,mode}));
 console.log(JSON.stringify({a,b,c,t,delta,mode,R,epsilon:3,seed,modulus:prime,rank:a*b*c}));
}
