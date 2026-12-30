/* Rational interval compiler for compact interior sectors and absolute-positive
   half neighborhoods. Prepend AOP-Half-Affine-Finite-Gate-Exact-Rational-Compiler-V2.js
   for Q/add/sub/mul/div/cmp/floor/ceil/abs/max/min.
   Candidate arithmetic certificate generator; sharpened grouped boundary-color Hall, requires source gate review.
*/
const I=(a,b=a)=>[rat(a),rat(b)];
const ia=(x,y)=>[add(x[0],y[0]),add(x[1],y[1])];
const is=(x,y)=>[sub(x[0],y[1]),sub(x[1],y[0])];
function im(x,y){const z=[mul(x[0],y[0]),mul(x[0],y[1]),mul(x[1],y[0]),mul(x[1],y[1])];z.sort(cmp);return [z[0],z[3]]}
function id(x,y){if(cmp(y[0],0n)<=0)throw Error("nonpositive denominator");return im(x,[div(1n,y[1]),div(1n,y[0])])}
const ic=(x,c)=>im(x,I(c)), ipp=x=>cmp(x[0],0n)>0;
const ilt=(x,y)=>cmp(x[1],y[0])<0;
const ile=(x,y)=>cmp(x[1],y[0])<=0;
const iabsmax=x=>cmp(x[1],neg(x[0]))>=0?x[1]:neg(x[0]);
const imax=(a,b)=>cmp(a,b)>=0?a:b, imin=(a,b)=>cmp(a,b)<=0?a:b;
function cone(rr,L){if(!ipp(rr))return false;const v=x=>add(x,div(1n,x));return cmp(imax(v(rr[0]),v(rr[1])),L)<0}
function groupedGate(P,tLo,tHi,En,Hn,T0){
 // Exact row-full A2 grouped literal; tLo/tHi integer conservative.
 const s=P+1n;
 if(tLo<=P)return false;
 for(let t=tLo;t<=tHi;t++){
   let G=max(3n,ceil(Q(s*(P+3n)+t*(1n+2n*s),s*P)));
   G=max(G,ceil(Q(t*(1n+2n*s),s*(t-P))));
   const M=G*(t-P+1n),Creq=t*M,R=G*s*P;
   if(!ipp(is(En,ic(T0,R+s*Creq))))return false;
   if(!ipp(is(Hn,ic(T0,G+Creq))))return false;
   if(!ipp(is(ic(En,Q(t-P,s*P)),ic(T0,G+Creq))))return false;
 }
 return true;
}
function norm(a,n,Ial,M){
 const A=a-n,P=a-2n,g=n*P,F=(n+1n)*P,C=a*P+1n,d=A-2n;
 const T0=I(0n,M===0n?0n:Q(1n,M)),ep=ic(T0,C);
 const s=id(ia(I(n),Ial),is(I(A),Ial));
 const H=is(Ial,ep),Z=ia(is(I(1n),Ial),ep);
 const K=ia(im(Ial,s),ep),E=is(K,ic(T0,g)),W=is(im(is(I(1n),Ial),s),ep),f=is(im(is(I(1n),ic(Ial,2n)),s),ic(ep,2n)),QQ=ia(W,ic(T0,F));
 if(![H,Z,K,E,W].every(ipp))throw Error("nonpositive core");
 const Deltamax=ia(ia(I(1n),s),ic(T0,P));
 const Dn=ia(ic(H,F),I(0n,Deltamax[1]));
 const rr=id(W,E),ZA=ia(im(H,rr),T0),ZA1=is(ZA,T0);
 const tLo=floor(mul(F,id(H,E)[0])),tHi=ceil(id(Dn,E)[1]);
 return {a,n,A,d,P,g,F,C,s,H,Z,K,E,W,f,QQ,T0,Dn,rr,ZA,ZA1,tLo,tHi,M};
}
function commonGate(N,basic=true){
 const {n,A,d,P,F,H,E,Z,T0}=N;
 if(!ipp(is(E,ic(T0,(n+1n)*(d+1n)))))return false;
 if(!ipp(is(Z,ic(T0,ceil(Q(n-1n,d+1n))))))return false;
 if(basic&&!ipp(is(E,ic(T0,F))))return false;
 return true;
}
function activeCone(N,L,half=false){
 const {H,E,W,rr,ZA,ZA1,T0}=N;
 if(!half){
   if(!ipp(is(W,E))||!ipp(is(ZA1,H)))return false;
   return cone(id(ZA,H),L)&&cone(id(ZA1,H),L)&&cone(rr,L);
 }
 // In absolute-positive half chart actual w/E>=1 and z_A-1>=h
 // from separate h*g/E>=2. Encoder only needs upper ratio bound.
 const u=ia(rr,id(T0,H));
 return cmp(add(u[1],div(1n,u[1])),L)<0;
}
function literalActive(N,L,half=false){
 if(N.A===2n){if(N.tLo<=N.P||!groupedGate(N.P,N.tLo,N.tHi,N.E,N.H,N.T0))return false;}
 else if(N.n===2n){if(N.tLo<2n*N.P)return false;}
 else if(N.tLo<N.P)return false;
 return true;
}
function raw3(N,half=false){
 const {a,n,A,g,H,Z,K,E,W,f,rr,ZA,T0}=N;
 const load=id(ic(H,n+1n),E);
 if(half){
    // Conditional f>=absolute threshold, actual positive, nominal interval
    // near 1/2 may include f lower<=0. Need linked regime Af<K uniformly
    // and exact f threshold implies hidden raw dimension inequalities.
    if(cmp(id(ic(f,A),K)[1],1n)>=0)return false;
    if(A===2n){
      if(!ipp(is(load,I(1)))||!ipp(is(is(I(2),load),id(ic(T0,3n*g),E))))return false;
      if(!ipp(is(E,ia(f,ic(T0,g)))))return false;
      if(!ipp(is(ic(H,2n),ZA)))return false;
    }else if(!ilt(load,I(2n*A-3n)))return false;
    // h*g/E>2 ensures actual z_A−1>=h (strict n2).
    if(!ipp(is(ic(id(H,E),g),I(2))))return false;
    return activeCone(N,3n,true)&&literalActive(N,3n,true);
 }
 const af=id(ic(f,A),K),possIII=cmp(af[0],1n)<=0,possII=cmp(af[0],2n)<=0&&cmp(af[1],1n)>=0;
 if(possIII){
   if(A===2n){
     if(!ipp(is(f,ic(T0,3n*g))))return false;
     if(!ipp(is(load,I(1)))||!ipp(is(is(I(2),load),id(ic(T0,3n*g),E))))return false;
     if(!ipp(is(E,ia(f,ic(T0,g))))||!ipp(is(ic(H,2n),ZA)))return false;
   }else{
     if(!ipp(is(ic(f,A-2n),ic(T0,3n*g)))||!ilt(load,I(2n*A-3n)))return false;
   }
 }
 if(possII){
   if(A===2n){if(!ilt(load,I(2))||!ipp(is(f,ic(T0,3n*g))))return false}
   else {if(!ipp(is(ic(f,A-1n),ic(T0,3n*g)))||!ilt(load,I(2n*A-2n)))return false}
 }
 return activeCone(N,3n)&&literalActive(N,3n);
}
function stack(N,L){return ipp(is(ic(N.f,N.A),ic(N.K,L-1n)))}
function fullWidth(N,L){
 if(!stack(N,L)||!activeCone(N,L)||!literalActive(N,L))return false;
 if(N.n===2n){
   // Only all-width sparse pair support beyond L=3.
   const {H,ZA,ZA1}=N;
   if(!ipp(is(ic(H,L),ZA1))||!ilt(is(ic(H,L),ZA1),ic(H,Q(3n,2n)))||!ipp(is(ZA,ic(H,L-2n))))return false;
 }
 return true;
}
function typed(N,k){
 if(!stack(N,k+3n))return false;
 const z0=is(N.Z,ic(N.H,k)),q0=is(N.QQ,ic(N.E,k));
 return ipp(z0)&&ipp(q0)&&cone(id(z0,N.H),3n)&&cone(id(q0,N.E),3n);
}
function a2Base(N){
 const L=N.n-1n,rw=is(N.W,N.E),az=is(N.ZA,N.H),az1=is(az,N.T0);
 return stack(N,N.n)&&ipp(is(rw,N.E))&&ipp(is(az1,N.H))&&cone(id(rw,N.E),L)&&cone(id(az,N.H),L)&&cone(id(az1,N.H),L)&&literalActive(N,L);
}
function a2Below(N,k){
 if(!stack(N,k+3n))return false;
 const z0=is(N.Z,ic(N.H,k)),T=is(N.W,ic(N.E,k)),gap=is(N.E,T);
 if(!ipp(z0)||!ipp(T)||!ipp(is(N.H,z0))||!ipp(is(gap,ic(N.T0,N.F))))return false;
 const m=ceil(id(N.Dn,gap)[1]),pad=I(0,mul(m,N.T0[1]));
 const l=is(N.H,pad),r=is(z0,pad);
 return ipp(l)&&ipp(r)&&cone(id(T,N.E),3n)&&cone(id(r,l),3n);
}
function a2Seam(N,k){
 if(!stack(N,k+3n))return false;
 const z0=is(N.Z,ic(N.H,k)),T=is(N.W,ic(N.E,k));
 if(!ipp(z0)||!ipp(T))return false;
 const m=ceil(id(N.Dn,N.E)[1]),pad=ic(N.T0,m);
 const dif=iabsmax(is(N.E,T)),mi=imin(N.E[0],T[0]);if(cmp(mi,dif)<=0)return false;
 const L=imin(N.H[0],is(z0,pad)[0]),Di=add(iabsmax(is(N.H,z0)),pad[1]);
 return cmp(sub(L,N.T0[1]),mul(m+1n,Di))>0;
}
function a2Above(N,k){
 if(!stack(N,k+3n))return false;
 const z0=is(N.Z,ic(N.H,k)),q0=is(N.QQ,ic(N.E,k)),de=N.n+1n;
 return ipp(is(z0,N.H))&&ipp(is(ic(N.H,2n),z0))&&ipp(is(q0,N.E))&&ipp(is(ic(N.E,2n),q0))&&ipp(is(is(q0,N.E),ic(N.T0,3n*de)))&&ipp(is(q0,ic(N.T0,de)));
}
function branchNames(a,n,al){
 const A=a-n,kstar=ceil(Q(a-2n,A-1n)),lammax=ceil(div(sub(1n,al[0]),al[0]));
 let ch=[["roundedBig",0n],["raw3",3n]];
 if(n===2n){for(let L=4n;L<=lammax+3n;L++)ch.push(["full",L]);return ch}
 for(let L=4n;L<=(A===2n?n-1n:n);L++)ch.push(["full",L]);
 if(A===2n){ch.push(["a2Base",n]);ch.push(["a2Below",n-1n],["a2Seam",n-1n],["a2Above",n-1n])}
 // Only k around lambda interval can meet cone; conservative enumeration bounded.
 const lammin=floor(div(sub(1n,al[1]),al[1]));
 for(let k=max(kstar,lammin-3n);k<=lammax+1n;k++)ch.push(["typed",k]);
 return ch;
}
function testBranch(a,n,al,M,ch){
 try{
  const N=norm(a,n,al,M);if(!commonGate(N))return false;
  switch(ch[0]){
   case "roundedBig":{const ks=N.n===2n?2n:ceil(Q(N.P,N.d+1n));const xx=id(N.QQ,N.E),yy=id(N.Z,N.H);return ipp(is(xx,I(ks+1n)))&&ipp(is(yy,I(ks+1n)))&&ipp(is(ic(N.f,N.A),im(ia(xx,I(2n)),N.K)));}
   case "raw3":return raw3(N);
   case "full":return fullWidth(N,ch[1]);
   case "typed":return typed(N,ch[1]);
   case "a2Base":return a2Base(N);
   case "a2Below":return a2Below(N,ch[1]);
   case "a2Seam":return a2Seam(N,ch[1]);
   case "a2Above":return a2Above(N,ch[1]);
  }
 }catch(e){return false}return false;
}
function coverCompact(a,n,al,maxDepth=60){
 const result=[];let queue=[[al,0]];
 while(queue.length){
  const [J,dep]=queue.pop(),cands=branchNames(a,n,J);
  // find strict nominal gate on full rational interval
  const ch=cands.find(c=>testBranch(a,n,J,0n,c));
  if(!ch){if(dep>=maxDepth)throw Error("nominal coverage failure at "+J.map(str));const mid=div(add(...J),2n);queue.push([[mid,J[1]],dep+1],[[J[0],mid],dep+1]);continue}
  let M=1n;while(!testBranch(a,n,J,M,ch)){M*=2n;if(M>2n**120n)throw Error("actual threshold search exceeded "+J.map(str))}
  result.push({alpha:J.map(str),branch:ch.map(String),M:M.toString()});
 }
 return result;
}
function coverHalfPositive(a,n,eps){
 if(n===1n)return {n:"1",charged:true,M:(24n*a+4n*a*(a-2n)+8n).toString()};
 for(let j=0;j<50;j++){
  const al=[sub(Q(1n,2n),eps),Q(1n,2n)];
  try{if(raw3(norm(a,n,al,0n),true)){
    let M=1n;
    while(true){try{if(commonGate(norm(a,n,al,M))&&raw3(norm(a,n,al,M),true))break}catch(e){}M*=2n;if(M>2n**120n)throw Error("half finite")}
    return {n:n.toString(),eps:str(eps),M:M.toString()}
  }}catch(e){}
  eps=div(eps,2n);
 }
 throw Error("half limit gap a="+a+" n="+n);
}
