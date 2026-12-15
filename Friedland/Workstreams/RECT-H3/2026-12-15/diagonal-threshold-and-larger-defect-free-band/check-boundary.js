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


for(const [a,b,structured] of [[5,5,false],[7,7,false],[5,7,true],[7,9,true],[9,9,true],[9,11,true],[11,15,true]]){
 const c=a+b-2,r=Math.ceil(a*b/2);
 let seed=1;
 while(seed<=12&&!witness(a,b,c,r,seed,structured))seed++;
 if(seed>12)throw Error(JSON.stringify({a,b,c,structured}));
 console.log(JSON.stringify({a,b,c,r,structured,seed,rank:a*b*c,prime}));
}
