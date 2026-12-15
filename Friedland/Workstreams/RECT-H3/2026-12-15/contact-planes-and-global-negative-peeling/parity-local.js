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
const {a,b,c,s,r,E,groups,parent,routes,bridge,chosen}=data; 
const {g,P,Q}=bridge[chosen], alpha=groups[P][0],beta=groups[Q][0],ctr=groups[g][3],left=chosen===P;
const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i));
let seed=83; const random=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%prime};
const randVec=n=>arr(n,i=>i?random():1);
const pts=arr(r,()=>[randVec(a),randVec(b)]);
function Wbasis(which){
 const U=pts.map(([x,y],j)=>{
  if(j===ctr){if(!which){x=pts[alpha][0];y=pts[beta][1];}
   else if(left){x=randVec(a);y=pts[beta][1];}else{x=pts[alpha][0];y=randVec(b);}}
  return x.flatMap(X=>y.map(Y=>X*Y%prime));});
 const piv=echelon(U);if(piv.length!==r)throw Error("radials "+which);
 const W=[];for(let j=0;j<a*b;j++)if(!piv.includes(j)){
  const v=arr(a*b,()=>0);v[j]=1;
  for(let i=r-1;i>=0;i--){let z=0;for(let k=piv[i]+1;k<a*b;k++)z+=U[i][k]*v[k];
   v[piv[i]]=(prime-z%prime)%prime;}
  W.push(v);
 }return W;
}
const Wf=Wbasis(true),Wg=Wbasis(false),dons=parent.flatMap((m,i)=>m===chosen?[i]:[]),J=[],nc=(dons.length+1)*E;
const emit=(fn,d,weight)=>{const row=arr(nc,()=>0);
 if(d<0||weight)row.splice(0,E,...Wf.map(F=>(prime+(d<0?1:-1)*(fn(F)%prime))%prime));
 if(d>=0)row.splice((d+1)*E,E,...Wg.map(F=>fn(F)%prime));
 J.push(row);
};
const xyeval=(i,j,F)=>pts[i][0].reduce((v,x,h)=>v+x*pts[j][1].reduce((w,y,k)=>w+y*F[h*b+k],0),0);
const mark=(i,d,w)=>{if(i===ctr)throw Error("special center is not in ordinary owner/negative groups");
 const [x,y]=pts[i];
 for(let h=1;h<a;h++)emit(F=>y.reduce((s,Y,j)=>s+Y*F[h*b+j],0),d,w);
 for(let j=1;j<b;j++)emit(F=>x.reduce((s,X,i)=>s+X*F[i*b+j],0),d,w);
};
for(const i of groups[chosen])mark(i,-1,0);
dons.forEach((g,d)=>groups[g].forEach((i,j)=>mark(i,d,j===s)));
for(const [g,p] of routes[chosen])for(let j=0;j<p;j++){
 const i0=groups[g][p],i1=groups[g][j];
 if(i0===ctr||i1===ctr)throw Error("bridge must be clean");
 emit(F=>xyeval(i0,i1,F),-1,0);emit(F=>xyeval(i1,i0,F),-1,0);
}
for(let j=0;j<3;j++){
 const k=groups[g][j];emit(F=>left?xyeval(k,beta,F):xyeval(alpha,k,F),-1,0);
}
const rank=echelon(J).length;if(rank!==nc)throw Error(JSON.stringify({rank,nc}));
console.log(JSON.stringify({a,b,c,r,chosen,assignedHigh:dons.length,columns:nc,rows:J.length,rank,modulus:prime}));
