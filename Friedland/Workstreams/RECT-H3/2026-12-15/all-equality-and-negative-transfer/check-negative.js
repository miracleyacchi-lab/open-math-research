// Independent dual block rank check for actual rank-one pairs, GF(1009).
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

function audit(a,b,c,s,donors,more,rseed){
 const offsets=[s];for(const t of donors)offsets.push(offsets.at(-1)+t);
 const r=Math.ceil(a*b*c/(a+b+c-2)), E=a*b-r, L=a+b-2;
 const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i));
 const pts=arr(r,()=>arr(2,k=>arr(k?b:a,i=>{
   rseed^=rseed<<13; rseed^=rseed>>>17; rseed^=rseed<<5;
   return i?(rseed>>>0)%prime:1;
 })));
 const M=pts.map(([x,y])=>x.flatMap(X=>y.map(Y=>X*Y%prime)));
 const piv=echelon(M);if(piv.length!==r) throw Error("radials not independent");
 const W=[];
 for(let j=0;j<a*b;j++)if(!piv.includes(j)){
   const v=arr(a*b,()=>0);v[j]=1;
   for(let i=r-1;i>=0;i--){let z=0;
     for(let l=piv[i]+1;l<a*b;l++)z+=M[i][l]*v[l];
     v[piv[i]]=(prime-z%prime)%prime;
   }W.push(v);
 }
 const J=[], zeros=arr(E,()=>0);
 const h=(i,f)=>W.map(F=>f(F)%prime);
 const evalAt=(i,j,F)=>pts[i][0].reduce((v,x,h)=>v+x*pts[j][1].reduce((w,y,k)=>w+y*F[h*b+k],0),0);
 for(let i=0;i<offsets.at(-1);i++){
   const [x,y]=pts[i];const emit=f=>{
     const V=h(i,f);
     const row=arr((donors.length+1)*E,()=>0);
     if(i<s)row.splice(0,E,...V);
     else {const d=offsets.findIndex(o=>i<o)-1;
       row.splice(0,E,...V.map(z=>(prime-(i-offsets[d]+1)*z%prime)%prime));
       row.splice((d+1)*E,E,...V);
     }J.push(row);
   };
   for(let h=1;h<a;h++)emit(F=>y.reduce((z,Y,j)=>z+Y*F[h*b+j],0));
   for(let j=1;j<b;j++)emit(F=>x.reduce((z,X,i)=>z+X*F[i*b+j],0));
 }
 let base=offsets.at(-1),C=donors.reduce((z,t)=>z+t*(t-1),0);
 for(const u of more){
   for(let i=base;i<base+u;i++)for(let j=base;j<base+u;j++)if(i!==j)
     J.push(h(i,F=>evalAt(i,j,F)).concat(arr(donors.length*E,()=>0)));
   base+=u; C+=u*(u-1);
 }
 const kS=E-s*(L-s+1),de=donors.reduce((z,t)=>z+t*(L-t+1)-E,0);
 const actual=(donors.length+1)*E-echelon(J).length,expected=Math.max(0,kS-C-de);
 if(de<=0||actual!==expected) throw Error(JSON.stringify({a,b,c,s,donors,more,E,C,de,kS,actual,expected}));
 console.log(JSON.stringify({a,b,c,s,donors,more,E,C,de,kS,actual,expected}));
}
for(const tuple of [[5,5,7,1,[2],[]],[5,5,8,1,[2],[]],[5,7,10,1,[2],[2]],[7,9,12,2,[3],[]],[5,9,13,1,[2,2],[]],[5,9,13,1,[2,3],[]],[5,7,12,1,[2,2],[]]]) audit(...tuple,47);
