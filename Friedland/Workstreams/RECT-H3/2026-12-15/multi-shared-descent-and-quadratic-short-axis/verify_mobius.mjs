const result = (()=>{
const P=1009,a=10,b=10,c=16,t=a-1,r0=47,rnew=57, A=a*b*c, B=a*b, C=a*c;
let state=160140501>>>0;
const rnd=()=>{state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%1008+1};
const vec=(n)=>Array.from({length:n},rnd), unit=(n,k)=>Array.from({length:n},(_,i)=>i===k?1:0);
const mod=(x)=>((x%P)+P)%P, mul=(x,y)=>x*y%P;
const inv=new Int32Array(P);inv[1]=1;for(let x=2;x<P;x++)inv[x]=P-Math.floor(P/x)*inv[P%x]%P;
const ranks=(rs,n)=>{
 let R=rs.slice(),k=0,d=1;
 for(let j=0;j<n&&k<R.length;j++){
   let h=k;while(h<R.length&&!R[h][j])h++;
   if(h===R.length)continue;
   if(h!==k){[R[h],R[k]]=[R[k],R[h]];d=P-d}
   const u=R[k],f=inv[u[j]];d=d*u[j]%P;
   for(let i=k+1;i<R.length;i++){
     const z=R[i];if(!z[j])continue;const q=P-z[j]*f%P;z[j]=0;
     for(let l=j+1;l<n;l++)z[l]=(z[l]+q*u[l])%P;
   }
   k++;
 }
 return {rank:k,det:k===n&&R.length===n?d:null};
};
const old=Array.from({length:r0},()=>[vec(a),vec(b),vec(c)]);
const u=Array.from({length:a},(_,i)=>i+1), v=[...u];
const y0=vec(b),z0=vec(c),dy=Array.from({length:t},()=>vec(b)),dz=Array.from({length:t},()=>vec(c));
const row=(n)=>new Int32Array(n), T=(i,j,k)=>(i*b+j)*c+k,F=(i,j)=>A+i*b+j,G=(i,k)=>A+B+i*c+k;
const add=(r,i,h)=>r[i]=mod(r[i]+h);
const block=(rs,a,b,c,x,y,z,N)=>{
 const f=(i,j,k)=>(i*b+j)*c+k, pj=y.findIndex(v=>v), pk=z.findIndex(v=>v);
 for(let i=0;i<a;i++){const rr=row(N);for(let j=0;j<b;j++)for(let k=0;k<c;k++)rr[f(i,j,k)]=y[j]*z[k]%P;rs.push(rr)}
 for(let j=0;j<b;j++)if(j!==pj){const rr=row(N);for(let i=0;i<a;i++)for(let k=0;k<c;k++)rr[f(i,j,k)]=x[i]*z[k]%P;rs.push(rr)}
 for(let k=0;k<c;k++)if(k!==pk){const rr=row(N);for(let i=0;i<a;i++)for(let j=0;j<b;j++)rr[f(i,j,k)]=x[i]*y[j]%P;rs.push(rr)}
};
const D=A+B+C+1,W=D-1, eq=[];
for(const p of old)block(eq,a,b,c,...p,D);
const oldRank=ranks(eq.map(r=>r.slice(0,A)),A);
for(const [x,y,z] of old)for(let arm=0;arm<2;arm++)for(let l=0;l<2;l++){
 const rr=row(D); for(let i=0;i<a;i++){
   const w=l?1:-(arm?u[i]:v[i]);
   for(let j=0;j<(arm?c:b);j++)add(rr,(arm?G:F)(i,j),x[i]*(arm?z:y)[j]*w);
 }
 if(!l)for(let j=0;j<b;j++)for(let k=0;k<c;k++)add(rr,T(a-1,j,k),-x[a-1]*(arm?y0[j]:y[j])*(arm?z[k]:z0[k]));
 eq.push(rr);
}
{
 let rr=row(D);for(let j=0;j<b;j++)rr[F(a-1,j)]=y0[j];rr[W]=1;eq.push(rr);
 rr=row(D);for(let k=0;k<c;k++)rr[G(a-1,k)]=z0[k];rr[W]=P-1;eq.push(rr);
 for(let i=0;i<a;i++){
   rr=row(D);for(let j=0;j<b;j++)for(let k=0;k<c;k++)rr[T(i,j,k)]=y0[j]*z0[k]%P;
   if(i<t){
    for(let j=0;j<b;j++)rr[F(i,j)]=mod((v[t]-v[i])*y0[j]);
    for(let k=0;k<c;k++)rr[G(i,k)]=mod((u[t]-u[i])*z0[k]);
   }eq.push(rr);
 }
}
const baseCount=eq.length, baseRan=ranks(eq.map(r=>r.slice()),D);
const rawRad=eq.slice(0,r0*(a+b+c-2)).map(r=>r.slice(0,A)); for(let i=0;i<a;i++){const rr=row(A);for(let j=0;j<b;j++)for(let k=0;k<c;k++)rr[T(i,j,k)]=y0[j]*z0[k]%P;rawRad.push(rr)} const oldPlusRadial=ranks(rawRad,A); const hRad=oldPlusRadial.rank-oldRank.rank;
const leading=eq.slice(); for(let i=0;i<t;i++){const rr=row(D);for(let j=0;j<b;j++)for(let k=0;k<c;k++)rr[T(i,j,k)]=y0[j]*z0[k]%P;leading.push(rr);}const leadingRank=ranks(leading.map(r=>r.slice()),D).rank-baseRan.rank;
const lambda=7;for(let i=0;i<t;i++){for(let j=0;j<b;j++)dy[i][j]=mod(dy[i][j]+lambda*u[i]*u[i]*y0[j]);for(let j=0;j<c;j++)dz[i][j]=mod(dz[i][j]+lambda*u[i]*u[i]*z0[j]);}
for(let j=0;j<t;j++){
 const i0=j===0?1:0;
 for(let i=0;i<t;i++)if(i!==j&&i!==i0){
 const rr=row(D), uf=inv[mod(u[i]-u[j])], uf0=inv[mod(u[i0]-u[j])], vf=inv[mod(v[i]-v[j])], vf0=inv[mod(v[i0]-v[j])];
 for(let k=0;k<b;k++)add(rr,F(j,k),(dy[i][k]-dy[j][k])*uf-(dy[i0][k]-dy[j][k])*uf0);
 for(let k=0;k<c;k++)add(rr,G(j,k),(dz[i][k]-dz[j][k])*vf-(dz[i0][k]-dz[j][k])*vf0);
 eq.push(rr);
 }
}
// Here v=u, so four-node barycentric weights annihilate 1,u,u^2.
for(let i=3;i<t;i++){
 const inds=[0,1,2,i], rr=row(D);
 for(const j of inds){
  let d=1;for(const k of inds)if(k!==j)d=mod(d*(u[j]-u[k]));const q=inv[d];
  for(let l=0;l<b;l++)add(rr,F(t,l),q*(v[j]-v[t])*dy[j][l]);
  for(let l=0;l<c;l++)add(rr,G(t,l),q*(u[j]-u[t])*dz[j][l]);
  for(let l=0;l<b;l++)for(let m=0;m<c;m++)add(rr,T(t,l,m),-q*(dy[j][l]*z0[m]+y0[l]*dz[j][m]));
 }eq.push(rr);
}
const reduced=ranks(eq.map(r=>r.slice()),D);
const zeroRestriction=ranks(eq.slice(r0*(a+b+c-2)).map(r=>r.slice(A)),B+C);
const raw=[],N=a*(b+2)*(c+2);
for(const [x,y,z] of old)block(raw,a,b+2,c+2,x,[...y,0,0],[...z,0,0],N);
for(let i=0;i<t;i++)block(raw,a,b+2,c+2,unit(a,i),[...dy[i],1,u[i]],[...dz[i],1,v[i]],N);
block(raw,a,b+2,c+2,unit(a,t),[...y0,1,u[t]],[...z0,1,v[t]],N);
const full=ranks(raw,N);
return {prime:P,seed:160140501,old:[a,b,c,r0],oldRows:r0*(a+b+c-2),oldRank,oldPlusRadial,hRad,leadingRank,new:[a,b+2,c+2,rnew],baseCount,baseRan,relationRows:eq.length-baseCount,reducedRows:eq.length,reduced,zeroRestriction,rawRows:raw.length,full};

})();
console.log(JSON.stringify(result,null,2));
if(result.oldRank.rank!==1598 || result.oldPlusRadial.rank!==1600 || result.hRad!==2 || result.leadingRank!==1 || result.baseRan.rank!==1798 || result.reduced.rank!==1861 || result.full.rank!==2160) process.exit(1);
