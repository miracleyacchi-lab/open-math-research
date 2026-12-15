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


const data=JSON.parse(require("node:fs").readFileSync(0,"utf8"));
const {a,b,c,r,s,groups,assignment,packets,u}=data,E=a*b-r,L=a+b-2;
let seed=19; const random=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%prime};
const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const pts=arr(r,()=>[arr(a,i=>i?random():1),arr(b,i=>i?random():1)]);
const M=pts.map(([x,y])=>x.flatMap(X=>y.map(Y=>X*Y%prime)));
const piv=echelon(M);if(piv.length!==r)throw Error("radials");
const W=[];for(let j=0;j<a*b;j++)if(!piv.includes(j)){
 const v=arr(a*b,()=>0);v[j]=1;
 for(let i=r-1;i>=0;i--){let z=0;for(let l=piv[i]+1;l<a*b;l++)z+=M[i][l]*v[l];
  v[piv[i]]=(prime-z%prime)%prime;}
 W.push(v);
}
const xy=(i,j,F)=>{const x=pts[i][0],y=pts[j][1];let z=0;
 for(let h=0;h<a;h++){let q=0;for(let k=0;k<b;k++)q+=y[k]*F[h*b+k];z+=x[h]*q;} return z%prime;};
const seen=new Set();
for(let target=0;target<u;target++){
 const donors=assignment[target]; if(seen.has(donors.length))continue;seen.add(donors.length);
 const J=[], nc=(donors.length+1)*E;
 const emit=(fn,d,weight)=>{const V=W.map(F=>fn(F)%prime), row=arr(nc,()=>0);
  if(d<0) row.splice(0,E,...V);else{
   if(weight)row.splice(0,E,...V.map(z=>(prime-z)%prime));
   row.splice((d+1)*E,E,...V);
  } J.push(row);
 };
 const mark=(i,d,w)=>{const [x,y]=pts[i];
  for(let h=1;h<a;h++)emit(F=>y.reduce((s,Y,j)=>s+Y*F[h*b+j],0),d,w);
  for(let j=1;j<b;j++)emit(F=>x.reduce((s,X,i)=>s+X*F[i*b+j],0),d,w);
 };
 for(const i of groups[target])mark(i,-1,0);
 donors.forEach((g,d)=>groups[g].forEach((i,j)=>mark(i,d,j===s)));
 for(const [g,p] of packets[target])for(let j=0;j<p;j++){
   const i0=groups[g][p], i1=groups[g][j];emit(F=>xy(i0,i1,F),-1,0);emit(F=>xy(i1,i0,F),-1,0);
 }
 const rank=echelon(J).length;
 if(rank!==nc)throw Error(JSON.stringify({target,rank,nc}));
 console.log(JSON.stringify({a,b,c,r,target,negativeDonors:donors.length,ordinaryCrossRows:packets[target].reduce((n,x)=>n+2*x[1],0),rank,rows:J.length,modulus:prime}));
}
