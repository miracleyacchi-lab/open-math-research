// Run with node split_replay.js. Exact integers modulo P, deterministic samples.
// k=3,...,12 use the same genuine labels at every target. No common gamma is imposed.
"use strict";
const P = 1009;
let seed = 67001;
const rand = () => (seed = (seed * 48271) % 2147483647) % P;
const mod = a => ((a % P) + P) % P;
const arr = (n,fn) => Array.from({length:n},(_,i)=>fn(i));
const vec = n => arr(n,rand), zero = n=>arr(n,()=>0);
const inv = [0,1]; for(let j=2;j<P;++j) inv[j]=mod(-Math.floor(P/j)*inv[P%j]);
const dot = (x,y)=>mod(x.reduce((s,v,i)=>s+v*y[i],0));
const times = (x,Q)=>Q.map(y=>dot(x,y));
const tensor = (x,y)=>x.flatMap(t=>y.map(u=>mod(t*u)));
const lin = (c,ys)=>arr(ys[0].length,i=>mod(ys.reduce((s,y,j)=>s+c[j]*y[i],0)));
const assert = (p,msg)=>{if(!p)throw Error(msg);};
function eliminate(rows,n,wantKernel=false) {
  const mat=rows.map(row=>Float64Array.from(row));
  const piv=[];
  for(let c=0;c<n && piv.length<rows.length;c++) {
    let i=piv.length, j=i;
    while(j<rows.length && mat[j][c]===0)j++;
    if(j===rows.length)continue;
    [mat[i],mat[j]]=[mat[j],mat[i]];piv.push(c);
    const a=mat[i],mul=inv[a[c]];
    for(let v=c;v<n;v++)a[v]=(mul*a[v])%P;
    for(let r=i+1;r<rows.length;r++){
      const b=mat[r],t=P-b[c];if(t===P)continue;
      for(let v=c;v<n;v++)b[v]=(b[v]+t*a[v])%P;
    }
  }
  if(!wantKernel)return piv.length;
  const kernel=[];
  for(let c=0;c<n;c++){
    if(piv.includes(c))continue;
    const w=zero(n);w[c]=1;
    for(let i=piv.length-1;i>=0;i--)w[piv[i]]=mod(-dot(w,mat[i]));
    assert(rows.every(row=>dot(row,w)===0),"kernel");
    kernel.push(w);
  }
  return kernel;
}
const rank = rows=>eliminate(rows,rows[0].length);
for(let k=3;k<=12;k++){
  const A=5,B=3*k,C=6*k+6,M=2*k;
  const full=h=>[(h+1)%5,(h+2)%5];
  const partial=h=>[(h+3)%5,(h+4)%5];
  const color=(h,i)=>partial(h)[(i<k-2||i===M-3)?0:1];
  const Y=arr(A,()=>arr(M,()=>vec(B))), Z=arr(A,()=>arr(M,()=>vec(C)));
  const Q=Y.map(y=>eliminate(y,B,true)); assert(Q.every(q=>q.length===k),"own");
  const T=arr(A,g=>eliminate([g,(g+4)%5,(g+3)%5].flatMap(h=>Z[h]),C,true));
  assert(T.every(t=>t.length===6),"third");
  const Yp=arr(A,h=>arr(A,g=>Y[h].map(y=>times(y,Q[g]))));
  const Zp=arr(A,h=>arr(A,g=>Z[h].map(z=>times(z,T[g]))));
  const W=arr(A,h=>arr(M,i=>{
    const J=arr(M,j=>j).filter(j=>j!==i),eq=[];
    for(const g of full(h)){
      const p=Yp[h][g][i],u=p.findIndex(x=>x!==0);
      assert(u>=0,"ordinary");
      for(let v=0;v<k;v++)if(v!==u)
        eq.push(J.map(j=>mod(Yp[h][g][j][v]*p[u]-Yp[h][g][j][u]*p[v])));
    }
    const ker=eliminate(eq,M-1,true);assert(ker.length===1,"d=1");
    const w=ker[0];w.splice(i,0,0);return w;
  }));
  const s=arr(A,()=>arr(A,()=>vec(M))), tau=11;
  const t=[tau];for(let i=1;i<M;i++)t.push(mod(t[i-1]*tau));
  assert(new Set(t).size===M,"slope collision");
  const outside=(h,g)=>partial(h).includes(g);
  const assigned=arr(A,()=>[]), gen=[],lim=[];
  for(let h=0;h<A;h++)for(let i=0;i<M;i++){
    for(const g of partial(h)){
      const a=tensor(Yp[h][g][i],Zp[h][g][i]);assigned[g].push(a);
      const r=zero(30*k);r.splice(6*k*g,6*k,...a);gen.push(r);lim.push(r);
    }
    const derivative=(g,mode)=>{
      if(!outside(h,g))return zero(6*k);
      const coeff=W[h][i].map((w,j)=>{
        if(j===i)return 0;
        const z=mode===0 ? Number(Math.min(i,j)===Math.min(i,M-2)) :
          mode===1 ? s[h][g][Math.min(i,j)] :
          mod((t[j]*s[h][g][j]-t[i]*s[h][g][i])*inv[mod(t[j]-t[i])]);
        return mod(w*z);
      });
      return tensor(lin(coeff,Yp[h][g]),Zp[h][g][i]);
    };
    const g=color(h,i);assigned[g].push(derivative(g,0));
    lim.push(arr(A,g=>derivative(g,1)).flat());
    gen.push(arr(A,g=>derivative(g,2)).flat());
  }
  const local=assigned.map(rank),rL=rank(lim),rG=rank(gen);
  assert(local.every(v=>v===6*k)&&rL===30*k&&rG===30*k,"projected ranks");
  let raw="not run";
  if(k===3){
    const delta=7,epsilon=13,rows=[];
    const unit=(n,i)=>arr(n,j=>Number(i===j));
    for(let h=0;h<A;h++)for(let i=0;i<M;i++){
      const x=arr(A,g=>g===h?1:mod(delta*t[i]*(outside(h,g)?epsilon*s[h][g][i]:1)));
      const y=Y[h][i],z=Z[h][i];
      for(let j=0;j<A;j++)rows.push(tensor(unit(A,j),tensor(y,z)));
      for(let j=0;j<B;j++)rows.push(tensor(x,tensor(unit(B,j),z)));
      for(let j=0;j<C;j++)rows.push(tensor(x,tensor(y,unit(C,j))));
    }
    raw=rank(rows);assert(raw===A*B*C,"literal tangent");
  }
  console.log(JSON.stringify({k,local,limit:rL,normalized:rG,raw}));
}
