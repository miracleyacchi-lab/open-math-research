'use strict';
// Signed floor finite coverage. Numeric gates here select actual mathematical constructions.
const Raw=(()=>{
const A=[0,1,2,3,4,5], list=f=>A.map(f), div=(x,y)=>Math.floor(x/y), ceil=(x,y)=>Math.ceil(x/y);
function geom(b,c){
 const t=c-b-4,r=div(6*b*c,b+c+4),E=6*b-r,sig=r*(b+c+4)-6*b*c,m=div(r,6), h=r%6;
 if(r%6===0||r%b===0)return {old:true,r,E};
 const sg=list(g=>div((g+1)*sig,6)-div(g*sig,6));
 const M=list(i=>m+div((i+1)*h,6)-div(i*h,6)),K=M.map(x=>b-x);
 const d=list(i=>M[i]+M[(i+1)%6]-b),n=d.map(x=>x+1);
 const ell=list(g=>c-M[g]-M[(g+5)%6]),N=list(g=>r-M[g]-M[(g+5)%6]);
 if(2*m<=b||A.some(i=>d[i]<2||K[(i+2)%6]<=d[i]||K[(i+3)%6]<=d[i]||ell[i]<=0))return {off:true,r,E};
 const X=list(g=>K[g]*ell[g]-N[g]+sg[g]), S=list(i=>M[i]*d[i]);
 let acc=0;const raw=list(i=>acc+=S[i]-X[(i+2)%6]);if(acc)throw Error("dual balance");
 const ymin=Math.min(...raw),C=raw.map(x=>x-ymin);
 const mix=true===A.every(i=>d[i]*2<=M[i]&&3*M[i]+M.filter((_,j)=>i!==j).sort((a,b)=>b-a).slice(0,3).reduce((a,b)=>a+b,0)-3*b<=M[i]);
 return {b,c,t,r,E,sig,m,sg,M,K,d,n,ell,N,X,S,C,mix,Kmax:Math.max(...K)};
}
function local(k,l,P,n){
 if(k<=0||l<=0)return 0;
 if(P<=l||k<=n)return Math.min(k,n)*Math.min(l,P);
 return Math.min(P*n,l*Math.max(n,Math.min(k,P-3)));
}
function reg(k,l,P,n,Q,d){
 if(k<=0||l<=0)return 0;
 if(k<=Math.min(n,d))return k*Math.min(l,P+Q);
 if(P>=l&&Q>=l&&P>=ceil(P*n,l)+3&&Q>=ceil(Q*d,l)+3)return Math.min(k*l,P*n+Q*d);
 let out=0;
 const bp=[0,k,n,n+1,P-3,P-2,div(P*n,l),ceil(P*n,l),k-d,k-d-1,k-(Q-3),k-(Q-2),k-div(Q*d,l),k-ceil(Q*d,l),div(k,2)];
 for(const p of bp)if(0<=p&&p<=k)out=Math.max(out,local(p,l,P,n)+local(k-p,l,Q,d));
 if(k<=n)out=Math.max(out,k*Math.min(P,l)+local(k,l-P,Q,d));
 if(k<=d)out=Math.max(out,k*Math.min(Q,l)+local(k,l-Q,P,n));
 return out;
}
function split(z,off){
 const y=z.C.map(x=>x+off), rem=list(i=>y[i]%z.d[i]),q=list(i=>div(y[i],z.d[i])),
 e=rem.map(a=>+(a!==0)),p=list(i=>z.M[i]-q[i]-e[i]);
 return {rem,p,q,e};
}
function mixedAt(z,off){
 const {K,d,n,ell}=z,{rem,p,q,e}=split(z,off);
 if(!z.mix||A.some(i=>p[i]<n[i]||q[i]<n[i]))return false;
 for(const g of A){
  const i=(g+4)%6,j=(g+3)%6,x=(g+1)%6,y=(g+2)%6,L=ell[g],k=K[g];
  if(Math.max(p[i],q[i],p[j],q[j])>k||L<2)return false;
  const s=e[i]*(n[i]-rem[i]),u=e[j]*(rem[j]+1),T=p[i]*n[i]+q[j]*n[j],h0=T+s+u;
  if(h0>k*L)return false;
  const rule=(V,l)=>reg(V,l,p[i],n[i],q[j],n[j]);
  if(rule(k,L)<T||k+rule(k,L-1)-T<Math.max(s,u)||2*k+rule(k,L-2)-T<s+u)return false;
  const sizes=[q[i],p[j],p[x],q[x],p[y],q[y]],res=[q[i]-d[i],p[j]-d[j],p[x]-d[x],q[x]-d[x],p[y]-d[y],q[y]-d[y]];
  const mn=Math.min(...res);
  if(mn>=k||mn*L+rule(k-mn,L)>=k*L)continue;
  for(let j=1;j<64;j++){
   let R=0,w=0;for(let t=0;t<6;t++)if(j&(1<<t)){R+=res[t];w+=sizes[t];}
   if(R<k&&R*L+rule(k-R,L)<Math.min(k*L,h0+w))return false;
  }
 }
 return true;
}
function repeatedAt(z,off){
 const {K,d,n,ell,N,sg,Kmax}=z,{rem,p,q,e}=split(z,off);
 if(A.some(i=>p[i]<Kmax||e[i]&&(p[i]<2*d[i]-rem[i]||p[i]-d[i]+rem[i]<K[(i+3)%6])))return false;
 let background=0;
 for(const g of A){
  const i=(g+4)%6,j=(g+3)%6,L=ell[g],k=K[g],P=p[i]+e[i],star=L-q[j]-e[j],
    delta=N[g]-p[i]-q[j]-e[i]-e[j]-sg[g];
  if(star<=0||delta<0||2*P>5*star||p[i]<(P<=2*star?k+3:k+5))return false;
  if(k*star<P*n[i]&&!(k>n[i]&&p[i]-L>=3*q[j]+1&&delta>=rem[i]+q[j]*(n[i]-d[j])))return false;
  if(delta<3*k){
   const kk=ceil(k*L-p[i]*n[i],L);
   if(L>p[i]||kk<0||kk>k||delta<3*kk)return false;
   background=Math.max(background,kk);
  }
 }
 if(background&&A.some(i=>p[i]<2*d[i]+background))return false;
 return true;
}
function boundedGate(z,power=0){
 if(z.old)return {kind:'G49B'};
 if(z.off)return null;
 const {M,C,S,d,n,Kmax}=z;
 const rhi=Math.min(...list(i=>d[i]*(M[i]-Kmax)-C[i]));
 for(let off=0;off<=Math.min(power?180:20,rhi);off++)if(repeatedAt(z,off))return {kind:'REP',off};
 if(!z.mix)return null;
 const lo=Math.max(...list(i=>d[i]*n[i]-C[i])),hi=Math.min(...list(i=>d[i]*(M[i]-n[i])-C[i]));
 if(lo>hi)return null;
 const cs=list(i=>S[i]-2*C[i]), mid=div(Math.max(...cs)+Math.min(...cs),4);
 const center=Math.min(hi,Math.max(lo,mid));
 for(let k=0;k<=(power?120:18);k++)for(const s of k?[k,-k]:[0]){const q=center+s;if(q>=lo&&q<=hi&&mixedAt(z,q))return {kind:'MIX',off:q};}
 if(power){for(let i=0;i<=32;i++){const q=lo+div((hi-lo)*i,32);if(mixedAt(z,q))return {kind:'MIX',off:q};}}
 return null;
}

return {geom,boundedGate};})();
const Relax=(()=>{
const A=[0,1,2,3,4,5], list=f=>A.map(f), div=(x,y)=>Math.floor(x/y), ceil=(x,y)=>Math.ceil(x/y);
function geom(b,c,relax=false){
 const t=c-b-4,r=div(6*b*c,b+c+4),E=6*b-r,sig=r*(b+c+4)-6*b*c,m=div(r,6), h=r%6;
 if(r%6===0||r%b===0)return {old:true,r,E};
 const sg=list(g=>div((g+1)*sig,6)-div(g*sig,6));
 const M=list(i=>m+div((i+1)*h,6)-div(i*h,6)),K=M.map(x=>b-x);
 const d=list(i=>M[i]+M[(i+1)%6]-b),n=d.map(x=>x+1);
 const ell=list(g=>c-M[g]-M[(g+5)%6]),N=list(g=>r-M[g]-M[(g+5)%6]);
 if(!relax ? (2*m<=b||A.some(i=>d[i]<2||K[(i+2)%6]<=d[i]||K[(i+3)%6]<=d[i]||ell[i]<=0)) : (2*m<b||Math.min(...d)<1||Math.min(...ell)<3))return {off:true,r,E};
 const X=list(g=>K[g]*ell[g]-N[g]+sg[g]), S=list(i=>M[i]*d[i]);
 let acc=0;const raw=list(i=>acc+=S[i]-X[(i+2)%6]);if(acc)throw Error("dual balance");
 const ymin=Math.min(...raw),C=raw.map(x=>x-ymin);
 const Dstar=M.slice().sort((a,b)=>b-a).slice(0,2).reduce((a,b)=>a+b,0)-b; const minK=Math.min(...K);
 const mix=relax? 2*Dstar<=minK&&A.every(i=>2*d[i]<=M[i]) : true===A.every(i=>d[i]*2<=M[i]&&3*M[i]+M.filter((_,j)=>i!==j).sort((a,b)=>b-a).slice(0,3).reduce((a,b)=>a+b,0)-3*b<=M[i]);
 return {b,c,t,r,E,sig,m,sg,M,K,d,n,ell,N,X,S,C,mix,Kmax:Math.max(...K)};
}
function local(k,l,P,n){
 if(k<=0||l<=0)return 0;
 if(P<=l||k<=n)return Math.min(k,n)*Math.min(l,P);
 return Math.min(P*n,l*Math.max(n,Math.min(k,P-3)));
}
function reg(k,l,P,n,Q,d){
 if(k<=0||l<=0)return 0;
 if(k<=Math.min(n,d))return k*Math.min(l,P+Q);
 if(P>=l&&Q>=l&&P>=ceil(P*n,l)+3&&Q>=ceil(Q*d,l)+3)return Math.min(k*l,P*n+Q*d);
 let out=(P>=l&&Q>=l&&P-3>=n&&Q-3>=d)?Math.min(k*l,Math.min(P*n,(P-3)*l)+Math.min(Q*d,(Q-3)*l)):0;
 const bp=[0,k,n,n+1,P-3,P-2,div(P*n,l),ceil(P*n,l),k-d,k-d-1,k-(Q-3),k-(Q-2),k-div(Q*d,l),k-ceil(Q*d,l),div(k,2)];
 for(const p of bp)if(0<=p&&p<=k)out=Math.max(out,local(p,l,P,n)+local(k-p,l,Q,d));
 if(k<=n)out=Math.max(out,k*Math.min(P,l)+local(k,l-P,Q,d));
 if(k<=d)out=Math.max(out,k*Math.min(Q,l)+local(k,l-Q,P,n));
 return out;
}
function split(z,off){
 const y=z.C.map(x=>x+off), rem=list(i=>y[i]%z.d[i]),q=list(i=>div(y[i],z.d[i])),
 e=rem.map(a=>+(a!==0)),p=list(i=>z.M[i]-q[i]-e[i]);
 return {rem,p,q,e};
}
function mixedAt(z,off){
 const {K,d,n,ell}=z,{rem,p,q,e}=split(z,off);
 if(!z.mix||A.some(i=>p[i]<n[i]||q[i]<n[i]))return false;
 for(const g of A){
  const i=(g+4)%6,j=(g+3)%6,x=(g+1)%6,y=(g+2)%6,L=ell[g],k=K[g];
  if(Math.max(p[i],q[i],p[j],q[j])>k||L<2)return false;
  const s=e[i]*(n[i]-rem[i]),u=e[j]*(rem[j]+1),T=p[i]*n[i]+q[j]*n[j],h0=T+s+u;
  if(h0>k*L)return false;
  const rule=(V,l)=>reg(V,l,p[i],n[i],q[j],n[j]);
  if(rule(k,L)<T||k+rule(k,L-1)-T<Math.max(s,u)||2*k+rule(k,L-2)-T<s+u)return false;
  const sizes=[q[i],p[j],p[x],q[x],p[y],q[y]],res=[q[i]-d[i],p[j]-d[j],p[x]-d[x],q[x]-d[x],p[y]-d[y],q[y]-d[y]];
  const mn=Math.min(...res);
  if(mn>=k||mn*L+rule(k-mn,L)>=k*L)continue;
  for(let j=1;j<64;j++){
   let R=0,w=0;for(let t=0;t<6;t++)if(j&(1<<t)){R+=res[t];w+=sizes[t];}
   if(R<k&&R*L+rule(k-R,L)<Math.min(k*L,h0+w))return false;
  }
 }
 return true;
}
function repeatedAt(z,off){
 const {K,d,n,ell,N,sg,Kmax}=z,{rem,p,q,e}=split(z,off);
 if(A.some(i=>p[i]<Kmax||e[i]&&(p[i]<2*d[i]-rem[i]||p[i]-d[i]+rem[i]<K[(i+3)%6])))return false;
 let background=0;
 for(const g of A){
  const i=(g+4)%6,j=(g+3)%6,L=ell[g],k=K[g],P=p[i]+e[i],star=L-q[j]-e[j],
    delta=N[g]-p[i]-q[j]-e[i]-e[j]-sg[g];
  if(star<=0||delta<0||2*P>5*star||p[i]<(P<=2*star?k+3:k+5))return false;
  if(k*star<P*n[i]&&!(k>n[i]&&p[i]-L>=3*q[j]+1&&delta>=rem[i]+q[j]*(n[i]-d[j])))return false;
  if(delta<3*k){
   const kk=ceil(k*L-p[i]*n[i],L);
   if(L>p[i]||kk<0||kk>k||delta<3*kk)return false;
   background=Math.max(background,kk);
  }
 }
 if(background&&A.some(i=>p[i]<2*d[i]+background))return false;
 return true;
}
function boundedGate(z,power=0){
 if(z.old)return {kind:'G49B'};
 if(z.off)return null;
 const {M,C,S,d,n,Kmax}=z;
 const rhi=Math.min(...list(i=>d[i]*(M[i]-Kmax)-C[i]));
 for(let off=0;off<=Math.min(power?180:20,rhi);off++)if(repeatedAt(z,off))return {kind:'REP',off};
 if(!z.mix)return null;
 const lo=Math.max(...list(i=>d[i]*n[i]-C[i])),hi=Math.min(...list(i=>d[i]*(M[i]-n[i])-C[i]));
 if(lo>hi)return null;
 const cs=list(i=>S[i]-2*C[i]), mid=div(Math.max(...cs)+Math.min(...cs),4);
 const center=Math.min(hi,Math.max(lo,mid));
 for(let k=0;k<=(power?120:18);k++)for(const s of k?[k,-k]:[0]){const q=center+s;if(q>=lo&&q<=hi&&mixedAt(z,q))return {kind:'MIX',off:q};}
 if(power){for(let i=0;i<=32;i++){const q=lo+div((hi-lo)*i,32);if(mixedAt(z,q))return {kind:'MIX',off:q};}}
 return null;
}

function relaxedMixed(b,c){
 const z=geom(b,c,true);if(z.old)return {old:true};if(z.off||!z.mix)return null;
 const {M,S,d,n,K,ell,N,r}=z,KM=Math.min(...K),need=list(i=>S[i]-K[(i+2)%6]*ell[(i+2)%6]+N[(i+2)%6]);
 // Feasible integer internal routes. For a given lower bound propagate cyclic capacity constraints.
 function one(start,ho){
  const y=start.slice();
  for(let z=0;z<6;z++)for(let i of A)y[i]=Math.max(y[i],y[(i+5)%6]+need[i]);
  if(A.some(i=>y[i]>ho[i]||y[i]<y[(i+5)%6]+need[i]))return null;
  return y;
 }
 const lo=list(i=>Math.max(d[i]*n[i],d[i]*(M[i]-KM)));
 const hi=list(i=>Math.min(d[i]*(M[i]-n[i]),d[i]*KM));
 if(A.some(i=>hi[i]<lo[i]))return null;
 const parent={...z,C:[],sg:[]};
 const tryY=y=>{if(!y)return null;parent.C=y;parent.sg=list(g=>S[(g+4)%6]-y[(g+4)%6]+y[(g+3)%6]-K[g]*ell[g]+N[g]);return mixedAt(parent,0)?{y,sg:parent.sg}:null;};
 const defaultShapes=[
  A.map(()=>.50),[.8,.5,.25,.5,.8,.85],[.3,.275,.4,.525,.325,.45],
  [.2,.35,.5,.65,.8,.35], [.8,.65,.5,.35,.2,.65],
 ];
 for(let k=0;k<=12;k++)defaultShapes.push(A.map(()=>k/12));
 for(let j=0;j<defaultShapes.length;j++)for(let k=0;k<6;k++){
  const q=defaultShapes[j],target=list(i=>Math.min(hi[i],Math.max(lo[i],Math.round(q[(i+k)%6]*S[i]))));
  let sol=tryY(one(target,hi));if(sol)return sol;
 }
 let h=17;const next=()=>{h=h*48271%2147483647;return h/2147483647;};
 for(let j=0;j<1200;j++){
  const target=list(i=>lo[i]+Math.floor(next()*(hi[i]-lo[i]+1)));
  const y=tryY(one(target,hi));if(y)return y;
 }
 return null;
}

return {A,list,div,geom,boundedGate,mixedAt};})();
const {A,list,div}=Relax;

function signedMid6(b,c,r,E){
 const L=b+4,f=E-L,N=9,sg=r*(L+c)-6*b*c, C=4*r+N*b-sg;
 if(b<31||2*E<=3*b||E>2*b||c<=L||r-1<c||r-1>5*(b-1)||r<=E)return null;
 for(let w=1;w<L;w++){
  const kk=Math.min(b,Math.floor(w*r/(r-N)));
  if((c-b)*(E-b)>=C){
   if(3*(b-kk)*b-(c-b)*(r-4*b)>=C)continue;
   if(c<4*b&&(4*b-c)*(E-b)*(b-kk)>=C*b)continue;
  }
  for(let g=1;g<=f;g++){
   const Z=w+g,H=E-Z;
   if((c-w)*H>(r-w)*(L-w)-1)continue;
   if(L*(c-w)*g<=f*(c-L)*w)continue;
   if(6*(L-w)*g*L+Math.max(0,L+c*E*w-c*L*Z)>L*Z*H)continue;
   return false;
  }
 }
 return true;
}
function signedHigh6(b,c,r,E){
 const L=b+4,f=E-L,d=f+4;if(c<=L||2*E>3*b||f<3||c<=E||r-1<c)return null;
 const ok=k=>(k*L-E)*f*(c-L)>=L*L*c&&k*L*f>=E*E;
 if(f>=10&&2*d<=b&&b<2*d+6&&ok(6))return {kind:"MOV",k:6};
 for(let k=4;k<=b-2*d;k++){
  if(!ok(k))continue;
  const b0=b-k,t=[0,1,2,3].map(i=>Math.floor((k+i)/4));
  const rr=t.map(x=>Math.max(0,d+x*f-b0));
  if(t.every((x,i)=>x*f<=b0&&2*rr[i]<=x*f)&&rr[1]+rr[2]+rr[3]<=2*d)return {kind:"TWO",k,t};
 }
 return null;
}
function literalPhysical6(b,c,r,E){
 const f=E-b-4,p=4,P=p+f,g=r-c;
 if(f<1||g<0||P<4)return null;
 const u=Math.floor(b/P),s=b%P;
 if(u<3)return null;
 if(s===0||u>=Math.max(3,11*f-2))return {kind:"uniformChain"};
 const good=(h,v)=>{const j=v&1,q=v.toString(2).split('1').length-1;return 5*f*u+5*(s-q)-f-(u+j+1)*g>=0;};
 for(let first=0;first<8;first++){
  const bs=[(first>>2)&1,(first>>1)&1,first&1], memo=new Set();
  function search(i,n,last){
   if(n>s||n+P-i<s)return false;
   if(i===P){
    let x=last;for(let j=0;j<3;j++){const v=2*x+bs[j];if(!good(j,v))return false;x=v%8;}
    return n===s;
   }
   const code=(i*(P+1)+n)*8+last;if(memo.has(code))return false;memo.add(code);
   for(const bit of [0,1]){
    const v=2*last+bit;if(!good(i,v))continue;
    bs.push(bit);if(search(i+1,n+bit,v%8))return true;bs.pop();
   }
   return false;
  }
  if(search(3,bs.reduce((a,b)=>a+b,0),first))return {kind:"explicitCyclicChain",bits:bs};
 }
 return null;
}


const F=(n,d)=>Math.floor(n/d);
const add=(x,y)=>[x[0]+y[0],x[1]+y[1]],sub=(x,y)=>[x[0]-y[0],x[1]-y[1]],sc=(x,n)=>x.map(v=>v*n),cn=n=>[n,0],ok=(x,n=0)=>x[0]>=n&&x[1]>=0;
const le=(x,y,n=0)=>ok(sub(y,x),n), min=xs=>xs.slice().sort((a,b)=>a[1]-b[1]||a[0]-b[0])[0],max=xs=>xs.slice().sort((a,b)=>b[1]-a[1]||b[0]-a[0])[0];
const ec=[6,5,4,4,3,2,2,1];
function check(s,u,j,B,C){
 let z=Math.ceil((B-u)/3);while(z%12!==j)z++;
 const b=[3*z+u,36],b0=b[0],e=ec[s];
 const kappa=16-2*s-3*e,sigma0=kappa*b0-e*(s+4),slope=kappa*36;
 const sg=list(g=>[F((g+1)*sigma0,6)-F(g*sigma0,6),slope/6]); // exact as B steps by12.
 const v=list(i=>F((i+1)*(2*u+e),6)-F(i*(2*u+e),6));
 const K=list(i=>[z+v[i],12]), M=list(i=>sub(b,K[i])), d=list(i=>sub(M[i],K[(i+1)%6]));
 const h=list(i=>min([d[i],sub(K[(i+3)%6],cn(1))]));
 const L=list(g=>[2*z+s+v[(g+5)%6]+v[g],24]), N=list(g=>sub([4*b0-e,144],add(M[(g+5)%6],M[g])));
 const times=(x,y)=>[x[0]*y[0],x[0]*y[1]+x[1]*y[0],x[1]*y[1]];
 const I=list(g=>{const i=(g+4)%6,a=times(M[i],d[i]),c=times(K[g],L[g]);if(a[2]!==c[2])throw Error("quadratic");return sub(add(sub(a,c),N[g]),sg[g]);});
 let acc=[0,0];const raw=I.map(x=>acc=add(acc,x));if(acc[0]||acc[1])throw Error("cyclic identity");
 const at=min(raw);
 const Cc=raw.map(x=>sub(x,at));if(Cc.some(x=>!ok(x)))return false;
 const Kplus=max(K), mu=list(i=>sub(M[i],K[(i+3)%6])), mumin=min(mu);
 const fam=(C,shift)=>{
  const Y=Cc.map(x=>add(x,[F(C*z,12)+shift,C]));
  const mail=list(i=>Y[(i+2)%6]);
  const l=list(i=>F(mail[i][0],h[i][0])), p=list(i=>sub(mail[i],sc(h[i],l[i]))), n=list(i=>sub(M[i],cn(l[i]+1)));
  for(let i of A) {
   const g=(i+2)%6,s=(i+3)%6,j=(i+5)%6;
   if(l[i]<0 || !ok(p[i],1)||!le(p[i],h[i],1)||!ok(d[i],1)||!le(d[i],K[g],1)||!le(d[i],K[s])||
     !le(Kplus,n[i])||!le(sub(add(K[s],d[i]),p[i]),n[i])||!le(add(M[i],cn(-l[i]+l[j]+1)),L[g]))return false;
   const bg=[(g+1)%6,(g+2)%6],R=l[i]+l[bg[0]]+1+l[bg[1]]+1;
   const Kminus=sub(K[g],add(p[j],cn(1)));
   const wide=mu.every(m=>le(Kplus,m))&&ok(Kminus,2*l[i]);
   const narrow=le(add(p[j],cn(1+R)),min([K[g],mumin]))&&ok(Kminus,R+l[i]);
   if(!wide&&!narrow)return false;
  }
  return {C,shift,l,p0:p.map(x=>x[0]),pSlope:p.map(x=>x[1]),minB:b0};
 };
 for(let q=1;q<24;q++)for(let u0=0;u0<=75;u0++)for(const p of u0?[u0,-u0]:[0]){const w=fam(q,p);if(w)return w;}
 return false;
}

const fixed={"3":88,"4":67,"5":263,"6":296,"7":178,"8":219,"9":222,"10":262,"11":305,"12":351,"13":400,"14":452,"15":507,"16":565,"17":626,"18":690,"19":757,"20":827,"21":900,"22":976,"23":1055,"24":1137,"25":1222};
const mixedFixtures=[{"z":[6,10,18,33,27],"y":[3,3,3,3,3,3]},{"z":[6,12,19,39,33],"y":[2,5,2,5,2,5]},{"z":[6,12,21,40,32],"y":[3,7,4,3,7,4]},{"z":[6,14,21,45,39],"y":[4,6,4,6,4,6]},{"z":[6,14,22,46,38],"y":[5,6,3,4,6,4]},{"z":[6,15,24,50,40],"y":[5,8,6,5,6,6]},{"z":[6,16,23,51,45],"y":[4,5,4,5,4,5]},{"z":[6,16,24,52,44],"y":[5,9,5,5,9,5]},{"z":[6,17,25,55,47],"y":[7,5,2,5,12,14]},{"z":[6,17,26,56,46],"y":[7,9,10,7,9,10]},{"z":[6,18,25,57,51],"y":[5,5,5,5,5,5]},{"z":[6,18,26,58,50],"y":[5,10,5,5,10,5]},{"z":[6,18,27,59,49],"y":[5,8,11,14,14,8]},{"z":[6,18,29,61,47],"y":[14,10,6,10,18,21]},{"z":[6,19,27,61,53],"y":[5,5,5,7,13,13]},{"z":[6,19,28,62,52],"y":[6,10,11,6,10,11]},{"z":[6,20,27,63,57],"y":[5,6,5,6,5,6]},{"z":[6,20,28,64,56],"y":[5,11,6,5,11,6]},{"z":[6,20,29,65,55],"y":[5,11,13,15,11,6]},{"z":[6,20,31,67,53],"y":[11,11,11,13,18,18]},{"z":[6,21,29,67,59],"y":[6,6,6,7,13,12]},{"z":[6,21,30,68,58],"y":[6,11,12,6,11,12]},{"z":[6,21,33,71,55],"y":[11,18,20,22,18,12]},{"z":[6,22,29,69,63],"y":[6,6,6,6,6,6]},{"z":[6,22,30,70,62],"y":[6,12,6,6,12,6]},{"z":[6,22,31,71,61],"y":[6,12,13,14,12,6]},{"z":[6,22,33,73,59],"y":[12,12,12,12,18,20]},{"z":[6,23,31,73,65],"y":[6,6,6,6,12,13]},{"z":[6,23,32,74,64],"y":[6,12,13,6,12,13]},{"z":[6,23,35,77,61],"y":[12,20,20,20,20,13]},{"z":[6,23,37,79,59],"y":[20,20,20,21,26,28]},{"z":[6,24,31,75,69],"y":[6,7,6,7,6,7]},{"z":[6,24,32,76,68],"y":[6,13,7,6,13,7]},{"z":[6,24,33,77,67],"y":[6,13,13,13,13,7]},{"z":[6,24,39,83,61],"y":[12,20,28,36,36,15]},{"z":[6,25,33,79,71],"y":[7,7,7,7,13,14]},{"z":[6,25,34,80,70],"y":[7,13,14,7,13,14]},{"z":[6,26,33,81,75],"y":[7,7,7,7,7,7]},{"z":[6,26,34,82,74],"y":[7,14,7,7,14,7]},{"z":[6,26,36,85,71],"y":[22,11,6,13,27,33]},{"z":[6,26,40,89,67],"y":[12,21,30,39,27,12]},{"z":[6,27,35,85,77],"y":[7,7,7,7,14,15]},{"z":[6,27,38,89,73],"y":[8,16,24,32,20,14]},{"z":[6,27,40,91,71],"y":[27,13,18,24,36,41]},{"z":[6,28,35,87,81],"y":[7,8,7,8,7,8]},{"z":[6,28,36,88,80],"y":[7,15,8,7,15,8]},{"z":[6,28,38,91,77],"y":[22,16,10,16,30,35]},{"z":[6,28,42,95,73],"y":[15,29,36,43,28,25]},{"z":[6,28,44,97,71],"y":[44,29,20,27,40,55]},{"z":[6,29,37,91,83],"y":[8,8,8,8,15,16]},{"z":[6,29,40,95,79],"y":[9,16,23,30,16,14]},{"z":[6,29,46,101,73],"y":[29,37,45,53,45,25]},{"z":[6,30,37,93,87],"y":[8,8,8,8,8,8]},{"z":[6,30,40,97,83],"y":[24,16,16,21,35,39]},{"z":[6,30,46,103,77],"y":[34,34,34,38,48,51]},{"z":[6,31,39,98,88],"y":[14,21,17,14,21,17]},{"z":[6,31,42,101,85],"y":[16,26,32,38,26,17]},{"z":[6,31,48,107,79],"y":[34,45,50,55,45,36]},{"z":[6,32,39,99,93],"y":[8,9,8,9,8,9]},{"z":[6,32,42,103,89],"y":[21,17,17,21,35,38]},{"z":[6,33,41,104,94],"y":[14,21,18,14,21,18]},{"z":[6,33,44,107,91],"y":[17,27,32,37,27,18]},{"z":[6,33,50,113,85],"y":[36,48,50,52,48,38]},{"z":[6,33,52,115,83],"y":[48,48,48,50,58,60]},{"z":[6,34,41,105,99],"y":[9,9,9,9,9,9]},{"z":[6,34,44,109,95],"y":[18,18,18,21,35,37]},{"z":[6,34,54,119,85],"y":[48,60,63,66,60,50]},{"z":[6,35,43,110,100],"y":[14,21,19,14,21,19]},{"z":[6,36,43,111,105],"y":[9,10,9,10,9,10]},{"z":[6,36,46,115,101],"y":[19,19,19,21,35,36]},{"z":[6,37,45,116,106],"y":[14,21,20,14,21,20]},{"z":[6,38,45,117,111],"y":[10,10,10,10,10,10]},{"z":[6,39,47,122,112],"y":[14,21,21,14,21,21]},{"z":[6,39,61,137,97],"y":[66,81,93,105,86,69]},{"z":[6,40,47,123,117],"y":[10,11,10,11,10,11]},{"z":[6,40,48,125,115],"y":[2,13,24,35,21,2]},{"z":[6,41,49,128,118],"y":[14,21,22,14,21,22]},{"z":[6,42,49,129,123],"y":[11,11,11,11,11,11]},{"z":[6,42,50,131,121],"y":[4,15,26,37,35,8]},{"z":[6,43,51,134,124],"y":[14,22,23,14,22,23]},{"z":[6,44,51,136,128],"y":[19,24,12,19,24,12]},{"z":[6,44,52,137,127],"y":[7,18,29,40,24,10]},{"z":[6,45,53,140,130],"y":[14,23,24,14,23,24]},{"z":[6,46,53,142,134],"y":[19,24,12,19,24,12]},{"z":[6,46,54,143,133],"y":[7,18,29,40,23,11]},{"z":[6,47,55,146,136],"y":[14,24,25,14,24,25]},{"z":[6,48,55,148,140],"y":[20,25,13,20,25,13]},{"z":[6,48,56,149,139],"y":[7,18,29,40,22,11]},{"z":[6,49,57,152,142],"y":[14,25,26,14,25,26]},{"z":[6,50,57,154,146],"y":[20,26,13,20,26,13]},{"z":[6,50,58,155,145],"y":[13,24,35,46,44,21]},{"z":[6,51,59,158,148],"y":[14,26,27,14,26,27]},{"z":[6,52,59,160,152],"y":[21,27,14,21,27,14]},{"z":[6,52,60,161,151],"y":[13,24,35,46,46,22]},{"z":[6,53,61,164,154],"y":[14,27,28,14,27,28]},{"z":[6,54,61,166,158],"y":[21,28,14,21,28,14]},{"z":[6,54,62,167,157],"y":[14,28,39,50,29,14]},{"z":[6,55,63,170,160],"y":[14,28,29,14,28,29]},{"z":[6,56,63,172,164],"y":[22,29,15,22,29,15]},{"z":[6,56,64,173,163],"y":[14,29,40,51,29,15]},{"z":[6,57,65,176,166],"y":[15,29,30,15,29,30]},{"z":[6,58,65,178,170],"y":[22,30,15,22,30,15]},{"z":[6,58,66,179,169],"y":[15,30,41,52,30,15]},{"z":[6,59,67,182,172],"y":[15,30,31,15,30,31]},{"z":[6,60,67,184,176],"y":[23,31,16,23,31,16]},{"z":[6,60,68,185,175],"y":[15,31,42,53,31,16]},{"z":[6,61,69,188,178],"y":[16,31,32,16,31,32]},{"z":[6,62,69,190,182],"y":[23,32,16,23,32,16]},{"z":[6,62,70,191,181],"y":[16,32,43,54,32,16]},{"z":[6,63,71,194,184],"y":[16,32,33,16,32,33]},{"z":[6,64,71,196,188],"y":[24,33,17,24,33,17]},{"z":[6,64,72,197,187],"y":[16,33,44,55,33,17]},{"z":[6,65,73,200,190],"y":[17,33,34,17,33,34]},{"z":[6,66,73,202,194],"y":[24,34,17,24,34,17]},{"z":[6,66,74,203,193],"y":[17,34,45,56,34,17]},{"z":[6,68,75,208,200],"y":[25,35,18,25,35,18]},{"z":[6,69,76,211,203],"y":[33,5,2,12,52,61]},{"z":[6,70,77,214,206],"y":[25,36,18,25,36,18]},{"z":[6,71,78,217,209],"y":[33,4,2,12,53,62]},{"z":[6,72,79,220,212],"y":[26,37,19,26,37,19]},{"z":[6,73,80,223,215],"y":[33,3,2,12,54,63]},{"z":[6,74,81,226,218],"y":[26,38,19,26,38,19]},{"z":[6,75,82,229,221],"y":[33,2,2,12,55,64]},{"z":[6,76,83,232,224],"y":[27,39,20,27,39,20]},{"z":[6,77,84,235,227],"y":[33,2,2,12,56,65]},{"z":[6,78,85,238,230],"y":[27,40,20,27,40,20]},{"z":[6,79,86,241,233],"y":[33,2,2,12,57,66]},{"z":[6,80,87,244,236],"y":[28,41,21,28,41,21]},{"z":[6,81,88,247,239],"y":[39,14,8,18,64,73]},{"z":[6,82,89,250,242],"y":[28,42,21,28,42,21]},{"z":[6,83,90,253,245],"y":[39,15,8,18,65,74]},{"z":[6,84,91,256,248],"y":[29,43,22,29,43,22]},{"z":[6,85,92,259,251],"y":[40,15,9,19,67,76]},{"z":[6,86,93,262,254],"y":[29,44,22,29,44,22]},{"z":[6,87,94,265,257],"y":[40,15,9,19,68,77]}];
const banded=[[9,16],[11,20],[12,20],[12,22],[13,21],[13,22],[13,24],[14,23],[14,26],[15,23],[15,26],[15,28],[16,25],[16,27],[16,28],[16,30],[17,29],[17,32],[18,30],[18,31],[18,32],[18,34],[19,31],[19,33],[19,34],[20,34],[20,35],[20,38],[21,35],[21,36],[21,40],[22,37],[22,39],[23,41],[23,44],[24,41],[24,46],[25,36],[25,38],[25,43],[25,45],[26,42],[26,47],[26,50],[27,44],[27,47],[27,52],[28,49],[28,51],[29,48],[29,53],[29,56],[30,38],[30,50],[30,53],[30,58],[31,50],[31,55],[31,57],[32,40],[32,52],[32,54],[32,59],[32,62],[33,56],[33,59],[33,64],[34,42],[34,56],[34,61],[34,63],[35,58],[35,60],[35,65],[35,68],[36,44],[36,58],[36,62],[36,65],[37,60],[37,62],[37,69],[38,46],[38,64],[38,66],[38,71],[39,63],[39,71],[40,65],[40,68],[40,75],[41,65],[41,70],[41,72],[42,67],[42,69],[42,77],[43,71],[43,74],[43,81],[44,71],[44,78],[45,52],[45,73],[45,75],[45,82],[46,73],[46,79],[47,54],[47,75],[47,77],[47,84],[48,81],[48,88],[49,56],[49,78],[50,83],[50,90],[51,58],[51,80],[51,87],[53,60],[55,62],[56,88],[57,64],[59,66],[61,68],[63,70],[65,72],[67,74],[16,42],[20,79],[30,91]];
const prior=process.argv.includes("--small-only");
const checkedMixed=new Map(mixedFixtures.map(q=>[q.z[1]+":"+q.z[2],q]));
const countsLower={G49B:0,MIX:0,REP:0,no:0,prior:0};
const countsHigh={};
const lowTable=[];
let verifiedMixed=0;
if(!prior){
 for(let b=6;b<2600;b++)for(let c=b+7;c<2*b;c++){
  const t=c-b-4;if(c>=5*(b-1))continue;
  if(fixed[t]&&b>=fixed[t]){countsLower.prior++;continue;}
  const z=Raw.geom(b,c),a=Raw.boundedGate(z);
  if(a){countsLower[a.kind]++;continue;}
  countsLower.no++;
  const fix=checkedMixed.get(b+":"+c);
  if(fix){
   const zz=Relax.geom(b,c,true),y=fix.y;
   if(zz.off||!zz.mix||fix.z[3]!==zz.r||fix.z[4]!==zz.E||y.length!==6||y.some(q=>q<0))throw Error("frozen mixed input guard");
   zz.C=y;
   zz.sg=list(g=>zz.S[(g+4)%6]-y[(g+4)%6]+y[(g+3)%6]-zz.K[g]*zz.ell[g]+zz.N[g]);
   if(zz.sg.some(x=>x>0)||zz.sg.reduce((a,b)=>a+b,0)!==zz.sig||!Relax.mixedAt(zz,0))throw Error("frozen mixed fixture fail "+b+":"+c);
   verifiedMixed++;continue;
  }
  lowTable.push([6,b,c,z.r,z.E]);
 }
 if(String(Object.values(countsLower))!=="552458,1073006,1687344,285,47435"||verifiedMixed!==135||lowTable.length!==150)throw Error("bounded c<2b mismatch");
} else {
 lowTable.push(...[[6,8,15,26,22],[6,9,16,29,25],[6,10,17,32,28],[6,10,19,34,26],[6,11,20,37,29],[6,11,21,38,28],[6,12,20,40,32],[6,12,22,41,31],[6,13,21,43,35],[6,13,22,44,34],[6,13,23,44,34],[6,13,24,45,33],[6,13,25,46,32],[6,14,23,47,37],[6,14,26,49,35],[6,14,27,50,34],[6,15,23,49,41],[6,15,26,52,38],[6,15,27,52,38],[6,15,28,53,37],[6,16,25,53,43],[6,16,27,55,41],[6,16,28,56,40],[6,16,29,56,40],[6,16,30,57,39],[6,16,31,58,38],[6,17,29,59,43],[6,17,32,61,41],[6,17,33,62,40],[6,18,30,62,46],[6,18,31,63,45],[6,18,32,64,44],[6,18,33,64,44],[6,18,34,65,43],[6,19,31,65,49],[6,19,33,67,47],[6,19,34,68,46],[6,19,35,68,46],[6,20,34,70,50],[6,20,35,71,49],[6,20,38,73,47],[6,21,35,73,53],[6,21,36,74,52],[6,21,40,77,49],[6,22,37,77,55],[6,22,39,79,53],[6,23,41,83,55],[6,23,44,85,53],[6,24,41,85,59],[6,24,46,89,55],[6,25,36,83,67],[6,25,38,85,65],[6,25,43,89,61],[6,25,45,91,59],[6,26,42,91,65],[6,26,43,91,65],[6,26,47,95,61],[6,26,50,97,59],[6,27,44,95,67],[6,27,45,95,67],[6,27,47,97,65],[6,27,52,101,61],[6,28,49,101,67],[6,28,51,103,65],[6,29,48,103,71],[6,29,49,103,71],[6,29,53,107,67],[6,29,56,109,65],[6,30,38,95,85],[6,30,50,107,73],[6,30,53,109,71],[6,30,58,113,67],[6,31,50,109,77],[6,31,55,113,73],[6,31,57,115,71],[6,32,40,101,91],[6,32,52,113,79],[6,32,54,115,77],[6,32,59,119,73],[6,32,62,121,71],[6,33,56,119,79],[6,33,59,121,77],[6,33,64,125,73],[6,34,42,107,97],[6,34,56,121,83],[6,34,61,125,79],[6,34,63,127,77],[6,35,58,125,85],[6,35,60,127,83],[6,35,65,131,79],[6,35,68,133,77],[6,36,44,113,103],[6,36,58,127,89],[6,36,62,131,85],[6,36,65,133,83],[6,37,60,131,91],[6,37,62,133,89],[6,37,69,139,83],[6,38,46,119,109],[6,38,64,137,91],[6,38,66,139,89],[6,38,71,143,85],[6,39,63,139,95],[6,39,64,139,95],[6,39,71,145,89],[6,40,65,143,97],[6,40,68,145,95],[6,40,75,151,89],[6,41,65,145,101],[6,41,70,149,97],[6,41,72,151,95],[6,42,67,149,103],[6,42,69,151,101],[6,42,77,157,95],[6,43,71,155,103],[6,43,74,157,101],[6,43,81,163,95],[6,44,71,157,107],[6,44,78,163,101],[6,45,52,139,131],[6,45,73,161,109],[6,45,75,163,107],[6,45,82,169,101],[6,45,83,169,101],[6,46,73,163,113],[6,46,79,169,107],[6,46,80,169,107],[6,47,54,145,137],[6,47,75,167,115],[6,47,77,169,113],[6,47,84,175,107],[6,48,81,175,113],[6,48,88,181,107],[6,49,56,151,143],[6,49,78,175,119],[6,49,79,175,119],[6,50,83,181,119],[6,50,90,187,113],[6,51,58,157,149],[6,51,80,181,125],[6,51,87,187,119],[6,53,60,163,155],[6,55,62,169,161],[6,56,88,199,137],[6,57,64,175,167],[6,59,66,181,173],[6,61,68,187,179],[6,63,70,193,185],[6,65,72,199,191],[6,67,74,205,197]]);
}
const highTable=[];
const addw=key=>{countsHigh[key]=(countsHigh[key]??0)+1;};
for(let b=6;b<150;b++)for(let c=2*b;c<5*(b-1);c++){
 const s=c-2*b,t=c-b-4;if(t<=2)continue;
 const r=div(6*b*c,b+c+4),E=6*b-r;
 if(s<=6&&b>=120){addw("IC120");continue;}
 if(s===7&&b>=27){addw("oneUnit");continue;}
 if(r%6===0||r%b===0){addw("G49B");continue;}
 if(s<=6&&E-2*b===ec[s]&&check(s,b%3,Math.floor(b/3)%12,b)){addw("ICExact");continue;}
 if(signedMid6(b,c,r,E)){addw("mid");continue;}
 if(signedHigh6(b,c,r,E)){addw("high");continue;}
 if(literalPhysical6(b,c,r,E)){addw("physical");continue;}
 const other=Relax.boundedGate(Relax.geom(b,c));if(other){addw(other.kind);continue;}
 highTable.push([6,b,c,r,E]);
}
if(highTable.length!==902||countsHigh.mid!==9244||countsHigh.high!==14949||countsHigh.physical!==1045||countsHigh.G49B!==5774||countsHigh.ICExact!==374||countsHigh.oneUnit!==123||countsHigh.IC120!==210||countsHigh.REP!==138)throw Error("upper bounded scan mismatch "+JSON.stringify(countsHigh));
const left=lowTable.concat(highTable).sort((x,y)=>x[1]-y[1]||x[2]-y[2]), misses=new Set(left.map(q=>q[1]+":"+q[2])),first=new Map();
for(const q of left){const key=q[1]+":"+q[3];if(!first.has(key))first.set(key,q);}
const frontier=[],least=new Map(),Band=new Set(banded.map(q=>q[0]+":"+q[1]));
for(let b=6;b<150;b++)for(let c=b;c<5*(b-1);c++){
 const r=div(6*b*c,b+c+4),v=least.get(r)??Infinity,k=b+":"+c;
 if(misses.has(k)){
  const row=first.get(b+":"+r);if(row[2]!==c)continue;
  if(c<v){frontier.push({a:6,b,c,r,E:row[4],seed:17,mode:Band.has(k)?"band":"chain",radius:Band.has(k)?1:0});least.set(r,c);}
 }else if(c<v)least.set(r,c);
}
if(first.size!==553||left.length!==1052||frontier.length!==549||frontier.filter(x=>x.mode==="band").length!==133)throw Error("frontier mismatch");
const report={full:!prior,countsLower,verifiedMixed,countsHigh,rawMisses:left.length,sameWidthRank:first.size,frontier};
console.log(JSON.stringify(report));
