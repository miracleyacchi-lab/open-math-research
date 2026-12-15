// Run with Node.js. Arithmetic here is exact: all intermediate integers
// are below 2^53 and the PRNG uses explicit 32-bit shift operations.
function check(ok) { if (!ok) throw Error("audit failed"); }
function terms(a,b,k,d) {
    const L=a+b-2, K=k*(L-k);
    let R=0;
    for(let j=d+1;j<=4;j++) R+=Math.min(k,j);
    const A=2*k+(d===0?1:2*d);
    const C=(b-k-d)*R-5*(k*(a+b-k)-5+d)-(d===0?5:0);
    return {L,K,A,C};
}
function endpoints(a,b,k,d) {
    const {L,K,A,C}=terms(a,b,k,d);
    return [A*a*b*(b+1)+(C-5*(b+1))*(L+b+1),
            (A*K+C)*(a*b-K)-5*K*L];
}
for(let a=4;a<30;a++) for(let k=2;k<a;k++) for(let d=0;d<5;d++) {
    if(a===4 && k===3 && d===0) continue;
    const b=Math.max(13,a,k+d+1);
    const [u,v,w]=[0,1,2].map(n=>endpoints(a,b+n,k,d));
    for(let j=0;j<2;j++) check(u[j]>=0 && v[j]-u[j]>=0 &&
                                w[j]-2*v[j]+u[j]>=0);
}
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
function witness(a,b,c,r,seed) {
    let state=seed;
    function rnd() {
        state^=state<<13; state^=state>>>17; state^=state<<5;
        return (state>>>0)%prime;
    }
    const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i));
    const vector=n=>arr(n,i=>i?rnd():1);
    const pts=arr(r,()=>[vector(a),vector(b),vector(c)]);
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
let total=0, maxSeed=0;
for(let a=4;a<=12;a++) for(let b=a;b<=12;b++)
for(let c=b+1;c<=a*b-a-b;c++) {
    const r=Math.ceil(a*b*c/(a+b+c-2));
    let needed=false;
    for(let k=2;k<a;k++) for(let d=0;d<=Math.min(4,b-k-1);d++) {
        const {K,A,C}=terms(a,b,k,d);
        if(K>=r && A*r-5*c+C<0) needed=true;
    }
    if(!needed) continue;
    let seed=1;
    while(seed<=8 && !witness(a,b,c,r,seed)) seed++;
    check(seed<=8); maxSeed=Math.max(maxSeed,seed); total++;
}
check(total===109);
console.log({total,maxSeed});
