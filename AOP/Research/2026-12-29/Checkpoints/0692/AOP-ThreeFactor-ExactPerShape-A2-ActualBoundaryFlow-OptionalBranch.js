/* Append this exact optional source-gated A2 branch after V17 arithmetic,
   V2 per-shape phys/exactNorm, and BoundaryFlow-Certificate.js.
   Candidate level until parent independent actual flow theorem and DAG accepted.
   No global scan. */
function exactA2BoundaryFlowCandidate(p,Glimit=16n){
 const N=exactNorm(p);if(!N||p.A!==2n||p.n<5n||!commonGate(N))return null;
 const {a,n,A,d,P,g,F,h,z,K,E,w,f,Qq,Delta}=p;
 const za=ceil(Q(h*w,E)),t=z-za,e=za*E-h*w;
 if(t<=P||e<0n||e>=E||t*E+e<h*F)return null;
 // Test only exact inherited shape/rank hypotheses, except replace old
 // literalActive width condition by the explicit actual boundary flow.
 let branch=null,L0=null;
 const af=id(ic(N.f,N.A),N.K),load=id(ic(N.H,n+1n),N.E);
 const possIII=cmp(af[0],1n)<=0,possII=cmp(af[0],2n)<=0&&cmp(af[1],1n)>=0;
 let rawOK=true;
 if(possIII){
  if(!ipp(is(N.f,ic(N.T0,3n*g)))||
     !ipp(is(load,I(1)))||
     !ipp(is(is(I(2),load),id(ic(N.T0,3n*g),N.E)))||
     !ipp(is(N.E,ia(N.f,ic(N.T0,g))))||
     !ipp(is(ic(N.H,2n),N.ZA)))rawOK=false;
 }
 if(possII){if(!ilt(load,I(2))||!ipp(is(N.f,ic(N.T0,3n*g))))rawOK=false;}
 if(rawOK&&activeCone(N,3n)){branch="a2-raw3-exact-flow";L0=3n;}
 if(!branch)for(let L=4n;L<=n-1n;L++){if(stack(N,L)&&activeCone(N,L)){branch="a2-full-exact-flow";L0=L;break;}}
 if(!branch){
   const L=n-1n,rw=is(N.W,N.E),az=is(N.ZA,N.H),az1=is(az,N.T0);
   if(stack(N,n)&&ipp(is(rw,N.E))&&ipp(is(az1,N.H))&&cone(id(rw,N.E),L)&&cone(id(az,N.H),L)&&cone(id(az1,N.H),L)){
     branch="a2-base-exact-flow";L0=L;
   }
 }
 if(!branch)return null;
 const cert=a2FlowCert(t,P,n+1n,E,h,e,Glimit);
 if(!cert)return null;
 return {level:"conditional-source-gated-floor-candidate",branch,L:String(L0),a:String(a),b:String(p.b),c:String(p.c),r:String(p.r),t:String(t),P:String(P),s:String(n+1n),E:String(E),h:String(h),e:String(e),flow:cert,upperLevel:"inherited-strict-PAPER"};
}
