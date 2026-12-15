// Replays the literal tangent rank of the B1 example (not a universal proof).
// Model: radial elimination then arms in a dimension c(ab-r) quotient.
for(const modulus of [1009,1013]){
const prime=modulus;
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

const [a,b,c]=[9,12,13];
const L=a+b-2,r=Math.ceil(a*b*c/(L+c));
let seed=1;
while(seed<=8 && !witness(a,b,c,r,seed)) seed++;
if(seed>8) throw Error("No full-rank witness");
console.log({modulus,seed,a,b,c,r,rank:a*b*c,quotientRank:c*(a*b-r)});
}
