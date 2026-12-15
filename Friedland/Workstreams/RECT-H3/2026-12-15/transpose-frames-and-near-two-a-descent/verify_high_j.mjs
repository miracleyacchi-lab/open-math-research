const result = (()=>{
const P=1009,a=7,b=9,c=10,t=3,g=a-t,r0=26,r1=33,A=a*b*c,B=a*b,C=a*c,D=A+B+C+g,N=a*(b+2)*(c+2);
const seed=160143001;let s=seed>>>0;
const rnd=()=>{s^=s<<13;s^=s>>>17;s^=s<<5;return (s>>>0)%1008+1};
const vec=(n)=>Array.from({length:n},rnd), unit=(n,k)=>Array.from({length:n},(_,i)=>i===k?1:0);
const mod=x=>((x%P)+P)%P;
const inv=Array(P).fill(0);inv[1]=1;for(let i=2;i<P;i++)inv[i]=P-Math.floor(P/i)*inv[P%i]%P;
const rr=(n=D)=>new Int32Array(n), add=(r,i,x)=>{r[i]=mod(r[i]+x)};
const T=(i,j,k)=>(i*b+j)*c+k,F=(i,j)=>A+i*b+j,G=(i,k)=>A+B+i*c+k,W=i=>A+B+C+i-t;
const rank=(rows,n)=>{const R=rows.map(r=>r.slice());let k=0,d=1;for(let j=0;j<n&&k<R.length;j++){
let h=k;while(h<R.length&&!R[h][j])h++;if(h===R.length)continue;
if(h!==k){[R[h],R[k]]=[R[k],R[h]];d=P-d}
let r=R[k],f=inv[r[j]];d=d*r[j]%P;
for(let i=k+1;i<R.length;i++){let z=R[i];if(!z[j])continue;let q=P-z[j]*f%P;z[j]=0;for(let l=j+1;l<n;l++)z[l]=(z[l]+q*r[l])%P;}k++;
}return {rank:k,det:k===n&&R.length===n?d:null}};
const block=(rs,a,b,c,x,y,z,N)=>{const f=(i,j,k)=>(i*b+j)*c+k,pj=y.findIndex(v=>v),pk=z.findIndex(v=>v);
for(let i=0;i<a;i++){const r=rr(N);for(let j=0;j<b;j++)for(let k=0;k<c;k++)r[f(i,j,k)]=y[j]*z[k]%P;rs.push(r)}
for(let j=0;j<b;j++)if(j!==pj){const r=rr(N);for(let i=0;i<a;i++)for(let k=0;k<c;k++)r[f(i,j,k)]=x[i]*z[k]%P;rs.push(r)}
for(let k=0;k<c;k++)if(k!==pk){const r=rr(N);for(let i=0;i<a;i++)for(let j=0;j<b;j++)r[f(i,j,k)]=x[i]*y[j]%P;rs.push(r)}
};
const old=Array.from({length:r0},()=>[vec(a),vec(b),vec(c)]),u=Array.from({length:a},(_,i)=>i+1);
const Ys=u.map(()=>vec(b)), Zs=u.map(()=>vec(c)), eq=[];
for(const x of old)block(eq,a,b,c,...x,D);
const oldRows=eq.length,oldRank=rank(eq.map(r=>r.slice(0,A)),A);
const scalar=(j,y,z,N=D)=>{const r=rr(N);for(let k=0;k<b;k++)for(let l=0;l<c;l++)r[T(j,k,l)]=y[k]*z[l]%P;return r};
const oldPlusShared=rank([...eq.map(r=>r.slice(0,A)),...u.slice(t).map((_,k)=>scalar(k+t,Ys[k+t],Zs[k+t],A))],A);
for(const [x,y,z] of old)for(let arm=0;arm<2;arm++)for(let l=0;l<2;l++){
 const r=rr();for(let i=0;i<a;i++){
   const w=l?1:-u[i];
   for(let j=0;j<(arm?c:b);j++)add(r,(arm?G:F)(i,j),x[i]*(arm?z:y)[j]*w);
   if(!l&&i>=t)for(let j=0;j<b;j++)for(let k=0;k<c;k++)add(r,T(i,j,k),-x[i]*(arm?Ys[i][j]:y[j])*(arm?z[k]:Zs[i][k]));
 }eq.push(r);
}
for(let s=t;s<a;s++){
 let r=rr();for(let j=0;j<b;j++)r[F(s,j)]=Ys[s][j];r[W(s)]=1;eq.push(r);
 r=rr();for(let k=0;k<c;k++)r[G(s,k)]=Zs[s][k];r[W(s)]=P-1;eq.push(r);
 eq.push(scalar(s,Ys[s],Zs[s]));
 for(let j=0;j<a;j++)if(j!==s){
  r=scalar(j,Ys[s],Zs[s]);
  for(let k=0;k<b;k++)add(r,F(j,k),(u[s]-u[j])*Ys[s][k]);
  for(let k=0;k<c;k++)add(r,G(j,k),(u[s]-u[j])*Zs[s][k]);
  if(j>=t)for(let k=0;k<b;k++)for(let l=0;l<c;l++)add(r,T(j,k,l),-Ys[s][k]*Zs[j][l]-Ys[j][k]*Zs[s][l]);
  eq.push(r);
 }
}
const base=rank(eq,D);
const sums=(X,Y)=>X.map((x,i)=>mod(x+Y[i]));
const Y=sums(Ys[t],Ys[t+1]),Z=sums(Zs[t],Zs[t+1]);
const common=(dy,dz)=>{const w=[inv[2],P-1,inv[2]], ys=vec(b).map((_,j)=>mod(w.reduce((s,x,i)=>s+x*dy[i][j],0))),zs=vec(c).map((_,j)=>mod(w.reduce((s,x,i)=>s+x*dz[i][j],0))); // rnd temporary vectors only set dimensions
 return Array.from({length:t},(_,k)=>{const r=rr();for(let j=0;j<b;j++)r[F(k,j)]=ys[j];for(let j=0;j<c;j++)r[G(k,j)]=zs[j];return r;});
};
const leadY=u.slice(0,t).map(v=>Y.map(x=>mod(v*v*x))),leadZ=u.slice(0,t).map(v=>Z.map(x=>mod(v*v*x)));
const leading=rank([...eq,...common(leadY,leadZ)],D);
const lam=7,dy=leadY.map(w=>sums(w.map(x=>mod(lam*x)),vec(b))),dz=leadZ.map(w=>sums(w.map(x=>mod(lam*x)),vec(c)));
const mixed=rank([...eq,...common(dy,dz)],D);
const raw=[];for(const [x,y,z] of old)block(raw,a,b+2,c+2,x,[...y,0,0],[...z,0,0],N);
for(let i=0;i<t;i++)block(raw,a,b+2,c+2,unit(a,i),[...dy[i],1,u[i]],[...dz[i],1,u[i]],N);
for(let i=t;i<a;i++)block(raw,a,b+2,c+2,unit(a,i),[...Ys[i],1,u[i]],[...Zs[i],1,u[i]],N);
const full=rank(raw,N);
return {P,seed,cols:D,baseRows:eq.length,oldRows,oldRank,oldPlusShared,base,leading,leadingIncrement:leading.rank-base.rank,mixed,rawRows:raw.length,rawCols:N,full};
})();
console.log(JSON.stringify(result,null,2));
if(result.oldRank.rank!==624 || result.oldPlusShared.rank!==628 || result.base.rank!==764 || result.leadingIncrement!==2 || result.mixed.det!==474 || result.full.det!==563) process.exit(1);
