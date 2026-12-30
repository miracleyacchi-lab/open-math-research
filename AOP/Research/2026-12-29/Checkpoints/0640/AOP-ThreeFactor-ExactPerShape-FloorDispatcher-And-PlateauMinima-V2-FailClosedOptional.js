
/* Exact per-shape sufficient floor dispatcher. Prepend standalone V6 compiler.
   All interval arguments are exact singleton rational values, not asymptotic.
   Codes "half-terminal-candidate" and "integer-tail-candidate" remain separately
   conditional on exact parent source audits; never convert arithmetic counts to rank. */
function phys(a,b,c,r){
 const n=r/b,A=a-n,d=A-2n,P=a-2n,g=n*P,F=(n+1n)*P,h=r-n*b,z=b-h,K=A*c-r,E=K-g,w=c-K,f=c-2n*K,Qq=w+F,Delta=a*b*c-r*(a+b+c-2n);
 return {a,b,c,r,n,A,d,P,g,F,h,z,K,E,w,f,Qq,Delta};
}
function exactNorm(p){
 const {a,b,c,n,A,d,P,g,F,h,z,K,E,w,f,Qq,Delta}=p;
 if(n<2n||A<2n||h<=0n||z<=0n||K<=0n||E<=0n||w<=0n||f<0n)return null;
 const za=ceil(Q(h*w,E)),t=z-za;
 if(t<0n)return null;
 return {a,n,A,d,P,g,F,C:a*P+1n,s:I(Q(c,b)),H:I(Q(h,b)),Z:I(Q(z,b)),K:I(Q(K,b)),E:I(Q(E,b)),W:I(Q(w,b)),f:I(Q(f,b)),QQ:I(Q(Qq,b)),T0:I(Q(1n,b)),Dn:I(Q(h*F+Delta,b)),rr:I(Q(w,E)),ZA:I(Q(za,b)),ZA1:I(Q(za-1n,b)),tLo:t,tHi:t,M:b};
}
function exactCompact(p){
 const N=exactNorm(p);if(!N||!commonGate(N))return null;
 const {n,A,d,P,E,K,w,f,h,z,Qq}=p;
 const x=Q(Qq,E),y=Q(z,h),ks=n===2n?2n:ceil(Q(P,d+1n));
 if(cmp(x,ks+1n)>0&&cmp(y,ks+1n)>0&&cmp(A*f,mul(add(x,2n),K))>0)return {id:"roundedBig"};
 if(raw3(N))return {id:"raw3"};
 if(n===2n){
   const za=ceil(Q(h*w,E));
   const vals=[Q(za,h),Q(za-1n,h),Q(w,E)];
   if(vals.every(v=>cmp(v,0n)>0)){
      let L=max(4n,floor(vals.map(v=>add(v,div(1n,v))).reduce(imax))+1n);
      if(fullWidth(N,L))return {id:"n2-full",L:String(L)};
   }
   return null;
 }
 for(let L=4n;L<=(A===2n?n-1n:n);L++)if(fullWidth(N,L))return {id:"full",L:String(L)};
 if(A===2n){if(a2Base(N))return {id:"a2Base"};const k=n-1n;if(a2Below(N,k))return {id:"a2Below"};if(a2Seam(N,k))return {id:"a2Seam"};if(a2Above(N,k))return {id:"a2Above"};}
 const kmin=max(ks,max(floor(sub(x,3n)),floor(sub(y,3n))));
 const kmax=min(min(floor(x),floor(y)),floor(Q(A*f,K))-2n);
 for(let k=kmin;k<=kmax;k++)if(typed(N,k))return {id:"typed",k:String(k)};
 return null;
}
function exactBoundedH(p){
 const {n,A,d,P,g,F,h,z,K,E,w,f,r}=p;
 if(n<2n||A<2n||h<1n||K<1n||E<1n||w<1n||f<0n||r-w<(2n*d+2n)*K)return null;
 const Mres=g-d-1n;if(Mres<1n)return null;
 const ell=min(E,d+1n),L=ceil(Q(P,ell)),Dded=h*(n+1n)*L,T0=max((n+1n)*L,1n+ceil(Q(E,Mres))),q=floor(Q(w,E))-T0;
 if(q<1n)return null;
 const wt=w-q*E,Nt=ceil(Q(h*(wt+F),E));
 if(Nt<Dded||h*q+Nt>z)return null;
 const M0=ceil(Q(n-1n,d+1n))+1n,Mmax=2n*M0-1n,Cmax=(n-1n)*Mmax,Pcount=floor(Q(z,M0)),Pord=Pcount-Nt;
 const Tspec=(n-1n)*(Nt-Dded);
 if(q<max(Mmax,Mmax*Nt+Tspec)||Pord<max(wt,(Mmax+Cmax)*(h+E)+1n)||(n-1n)*(z-Mmax*Nt)<w)return null;
 return {id:"bounded-h",q:String(q),T0:String(T0),Ntail:String(Nt),Dded:String(Dded)};
}
function primitivePossible(a,b,c,r,R,D,V){let G=lcm(lcm(gcd(r,a),gcd(r,b)),gcd(r,c)),delta=R*D-V;
 // Exact finite necessary congruence condition. Use modular inverse via Euclid or direct small period.
 function exists(x,e){
   let d=gcd(r,x);if(e%d)return false;let mod=x/d;if(mod===1n)return true;
   let u=0n,v=1n,aa=mod,bb=(r/d)%mod;
   while(bb){let q=aa/bb;[aa,bb]=[bb,aa-q*bb];[u,v]=[v,u-q*v]}
   let sol=((u*(e/d))%mod+mod)%mod;return sol<=D-x;
 }
 for(let e=G;e<=delta;e+=G){let t=delta-e-1n;if(t<0n||t*(t+1n)/2n<e)break;
    if(exists(a,e)&&exists(b,e)&&exists(c,e))return true;
 }
 return false;
}
function lcm(x,y){return x/gcd(x,y)*y}
function perShape(a0,b0,c0,opts={}){
 let a=BigInt(a0),b=BigInt(b0),c=BigInt(c0);if(!(7n<=a&&a<=b&&b<=c&&a<=160n))throw Error("sorted a 7..160");
 let ab=a*b,L=a+b-2n,D=L+c,V=ab*c,r=V/D,R=(V+D-1n)/D,Eold=ab-r,fOld=Eold-L,dOld=Eold-b,tOld=c-L;
 let result={a:String(a),b:String(b),c:String(c),r:String(r),R:String(R),level:"unresolved",id:"none"};
 function pass(id,detail={},upperLevel="inherited-strict-PAPER"){return {...result,level:"floor-sufficient",id,detail,upperLevel}}
 function candidate(id,detail={}){return {...result,level:"conditional-arithmetic-candidate",id,detail,upperLevel:"inherited-strict-PAPER"}}
 if(c>=ab-L)return {...result,level:"classified-unbalanced",id:"unbalanced-law",upperLevel:"independent-unbalanced"};
 if(c===b){
   if(a===7n)return pass("a7-square-complete",{},"independent-square");
   return result; // other squares need their separate exact upper/floor table
 }
 if(c===L)return pass("diagonal",{},"independent-diagonal");
 const R0=(a-1n)*(b-1n);
 if(c>=R0-floor(Q(R0,a+b-1n)))return pass("high-boundary",{},"accepted-ledger-boundary");
 if(r===R)return pass("perfect-strict-PAPER");
 if(r===R0&&(a>=8n||b>=5n*(a-1n)&&c>=ceil(Q(R0*L,L+1n))))return pass("high-f1");
 if(c<=L){let tau=L-c;if(r===floor(Q(a*(2n*b-tau),4n)))return pass("short-V3")}
 if(b>=400n*a&&tOld>=26n&&c<2n*b)return pass("wide");
 if(b>=24n*a&&fOld>=2n&&2n*dOld<=b+a-4n)return pass("charged");
 if(a>=26n&&b>=a*a&&4n*Eold<=a*L&&opts.folded===true)return candidate("folded-audit-source-check");
 if(a>=88n&&10n<=tOld&&tOld*tOld<=a*b&&c<2n*b)return pass("early-Hall");
 if(!primitivePossible(a,b,c,r,R,D,V))return pass("primitive-conditional");
 for(const [B,C] of [[b,c],[c,b]]){
    const p=phys(a,B,C,r);
    if(p.n>=1n&&p.n<=a-2n&&p.h===0n&&B>=p.n&&B<=r&&C<=r){
      const Dloc=p.K-p.n*(p.d+1n);
      if(p.K<=0n||Dloc<=0n||C>=p.A*p.K)return pass("integer-left",{B:String(B)});
    }
    const ex=exactCompact(p);if(ex)return pass(ex.id,{...ex,B:String(B)});
    const tail=exactBoundedH(p);if(tail&&opts.tail===true)return candidate(tail.id,{...tail,B:String(B)});
    // The half finite-gate code was separately author-derived; expose candidates
    // only unless explicit opts.half flag after source-level acceptance.
    if(p.K>0n&&p.h>0n&&opts.half===true){try{const v=compiler(a,p.n,p.f,p.z-p.h);if(v.K&&v.branch!=="eventually no true floor"&&p.K>=BigInt(v.K))return candidate("half-terminal",{branch:v.branch,B:String(B),Kthreshold:v.K})}catch(e){}}
 }
 return result;
}
function ceilInt(x,y){if(y<=0n)throw Error("den");return (x+y-1n)/y}
function fixedBMinPlateaus(a0,b0){
 let a=BigInt(a0),b=BigInt(b0),ab=a*b,L=a+b-2n,end=(a-1n)*(b-1n),first=b+1n,rs=ab*first/(L+first),re=ab*end/(L+end),out=[];
 for(let r=rs;r<=re;r++){if(ab<=r)continue;let c=max(first,ceilInt(r*L,ab-r));if(c>end||ab*c/(L+c)!==r)continue;let maxC=min(end,ceilInt((r+1n)*L,ab-r-1n)-1n);
   out.push({r:String(r),cMin:String(c),cMax:String(maxC),...perShape(a,b,c)});
 }
 return out;
}

/* Coordinatewise proof provenance: every supplied lower seed must be an actual
   independently accepted subabundant tangent-rank certificate. No mere rank counts.
   Sort dimensions since Segre factors permute. */
function lowerDominatingSeed(a,b,c,r,seeds){
 const q=[BigInt(a),BigInt(b),BigInt(c)].sort((x,y)=>x<y?-1:x>y?1:0);
 for(const s of seeds){
    if(!s.accepted)continue;
    let p=s.shape.map(BigInt).sort((x,y)=>x<y?-1:x>y?1:0);
    if(p.length!==3||BigInt(s.r)<BigInt(r)||!p.every((x,i)=>x<=q[i]))continue;
    const prod=p.reduce((x,y)=>x*y,1n);if(BigInt(r)>prod/p[2])continue;
    return {id:"lower-monotone-dominance",source:s.source,shape:s.shape,r:String(s.r)};
 }return null;
}
