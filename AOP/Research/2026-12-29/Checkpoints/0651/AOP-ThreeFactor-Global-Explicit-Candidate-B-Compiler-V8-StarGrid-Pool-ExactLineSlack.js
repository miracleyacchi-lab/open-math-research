/* GLOBAL fixed-min arithmetic cutoff compiler, candidate.
   Prepend exact half compiler V2 and compact interval compiler V5 grouped boundary Hall.
   No rank computation. Numeric results require mathematical differential
   audit and actual accepted source scopes as recorded in accompanying notes.
*/
const Bmax=(...q)=>q.reduce((x,y)=>max(x,y),1n);
function shortB(a){const P=a-2n;return max(a,floor(Q(a*P*P-P,2n))+1n)}
function squareB(a){const s=(a-1n)/2n;return (a%2n===0n)?shortB(a):max(shortB(a),s+1n+2n*a*(s+1n)*(s+1n))}
function boundedH(a,n,H0,splus,smin=Q(n,a-n)){
 const A=a-n,P=a-2n,d=A-2n,F=(n+1n)*P,g=n*P;
 const Emax=ceil(add(mul(H0+1n,splus),2n)),Kmax=Emax+g;
 const Mres=g-d-1n,Lstar=ceil(Q(P,d+1n)),S=1n+ceil(Q(Emax,Mres));
 const T0max=max(F,S),HLmax=max(H0+ceil(div(P,smin)),H0*Lstar);
 const HTmax=max((n+1n)*HLmax,H0*S),Nmax=HTmax+H0+ceil(div(F,smin))+1n;
 const WTmax=Emax+max((n+1n)*max(P+d+1n,Emax*Lstar),Emax*S);
 const L0=ceil(Q(n-1n,d+1n)),Mmax=2n*(L0+1n)-1n,Cmax=(n-1n)*Mmax,Bstar=Mmax+Cmax;
 const Qreq=max(Mmax,(Mmax+n-1n)*Nmax),Preq=Nmax+max(WTmax,Bstar*(H0+Emax)+1n);
 return Bmax(ceil(div(Kmax+Emax*(Qreq+T0max+1n),smin)),H0+Mmax*(Preq+1n),ceil(div((n-1n)*(H0+Mmax*Nmax),sub(n-1n,splus))),ceil(div((2n*d+2n)*Kmax,sub(n,splus))),ceil(div(2n*Kmax,smin)),a+H0+Mmax,(H0+1n)*P);
}
function intPositive(a,n){
 const A=a-n,P=a-2n,g=n*P,F=(n+1n)*P,C=a*P+1n,d=A-2n;
 const ep=Q(1n,128n*a),smin=Q(n,A),splus=div(add(n,ep),sub(A,ep));
 if(cmp(splus,n-1n)>=0)throw Error("positive integer aspect gate");
 const E0=Bmax(ceil(Q(4n*g,4n*A-5n)),(n+1n)*(d+1n)),H0=ceil(div(E0,smin));
 const B=Bmax(64n*a*C,16n*A*F,A*(g+a+1n),2n*(ceil(Q(n-1n,d+1n))+1n),boundedH(a,n,H0,splus,smin));
 return {eps:ep,B};
}
function bothNegativeBound(a){
 const P=a-2n,C=a*P+a+1n,Bbase=C+a+1n,Bex=C*(C+a*P)+1n;
 let B=Bex,pairs=0n;
 for(let t0=ceil(Q(a,2n));t0<=a-2n;t0++){
   const A0=a-t0;
   for(let s0=1n;s0<=C;s0++){
    const lo=max(1n,ceil(Q(A0*t0*P-t0*s0,A0))),hi=min(C,floor(Q(A0*t0*P+a-t0*s0,A0)));
    for(let sp0=lo;sp0<=hi;sp0++){
      if((s0-sp0)%gcd(t0,A0)!==0n)continue;
      if(t0===A0&&s0===sp0)continue;
      let t=t0,A=A0,s=s0,sp=sp0,M=t*s+A*sp-A*t*P,Cb=A*(t-1n),Bb=t*(A-1n);
      if(s<Cb){[t,A]=[A,t];[s,sp]=[sp,s];Cb=A*(t-1n);Bb=t*(A-1n)}
      const G=A*s+t*sp+A*t*P-a*s*sp;
      if(M===a&&G<=0n)continue;
      pairs++;
      let D=1n,e=0n;
      if(sp<Bb){e=A*(Bb-sp);D=1n+ceil(Q(e,t))}
      if(M>0n&&sp<Bb)D=min(D,1n+ceil(Q(A,t)));
      if(M===0n&&sp<Bb&&sp>=A-1n)D=min(D,ceil(Q(A,t))+2n);
      if(M===0n&&A===2n)D=max(D,ceil(Q(a,t-2n)));
      if(M===0n&&sp<A-1n){
        const h=A-1n-sp,J=A*h;
        const old=Bmax(D,1n+ceil(Q(J,A)),1n+ceil(Q(e+A,t)));
        const star=Bmax(ceil(Q(A,t))+2n,min(2n+ceil(Q(J,sp)),ceil(Q(A,t))+2n*h+2n));
        D=min(old,star);
        // D=4 explicit validated allocation for t2,A5,s'=2 only.
        if(t===2n&&A===5n&&sp===2n)D=min(D,4n);
      }
      const p=A*D,q=t*D,pool=M===0n?D+2n:D;
      const bmin=Bmax(Bbase,s*(t*t*pool+1n)),cmin=Bmax(Bbase,sp*(A*A*pool+1n));
      const rmin=M<a?max(1n,floor(Q(-G,a-M))+1n):1n;
      const base=Bmax(bmin,ceil(Q(A*cmin+s-sp,t)),ceil(Q(s+rmin,t)));
      // Every compatible residue class has first b0<base+p and c0<=ceil((t*(base+p)+sp-s)/A).
      const bu=base+p,cu=ceil(Q(t*bu+sp-s,A)),ru=t*bu-s;
      const E0=max(0n,ceil(Q((a-M)*ru+G,A*t)));
      const line=min(bu+E0*p,cu+E0*q)+1n;
      B=max(B,line);
    }
   }
 }
 return {B,pairs};
}
function oddSmallGapBound(a){
 const n=(a-1n)/2n,P=a-2n;let B=shortB(a),checks=[];
 for(let q=1n;q<=25n;q++)for(let p=0n;p<=1n;p++){
  let L=add(Q(a*p,2n),Q(a*q,4n)),tau=sub(L,floor(L));if(cmp(tau,0n)===0)tau=Q(1n);
  let fr=sub(Q(a*q,2n),mul(2n,tau));if(fr[1]!==1n)throw Error("f noninteger");const f=fr[0],d0=a*(P+q)-f;
  const v=compiler(a,n,f,d0);
  if(!v.K)throw Error("unexpected odd gap infeasible");
  const plateau=floor(Q(a*q*(2n*P+q)-2n*P-q,2n))+1n,bx=max(BigInt(v.cSort),plateau);
  B=max(B,bx);checks.push({q:String(q),parity:String(p),B:String(bx)});
 }
 return {B,checks};
}
function globalCandidate(a0){
 const a=BigInt(a0),P=a-2n,C=a*P+a+1n;
 let Bsmall=Bmax(400n*a,shortB(a),P+25n),smallInfo;
 if(a%2n===1n){smallInfo=oddSmallGapBound(a);Bsmall=max(Bsmall,smallInfo.B)}
 else Bsmall=max(Bsmall,boundedH(a,a/2n,ceil(Q(25n*a,4n))+1n,Q(51n,50n),Q(1n)));
 const Bsquare=squareB(a),Ben=Bmax(24n*a,4n*C),Bint=bothNegativeBound(a);
 const half=compileSeparatedHalf(a);
 let B=Bmax(Bsmall,Bsquare,Ben,Bint.B,BigInt(half.separatedHalfSortCutoff)),windows=[],intPos=[],halfPos=[],covers=[];
 // sorted underlying density range requiring compact checker
 const low=Q(2n*a,3n),high=sub(a,Q(5n,4n));
 for(let t=2n;t<=a-2n;t++){
  const center=Q(t);if(cmp(center,sub(low,1n))<0)continue;
  const v=intPositive(a,t),u=intPositive(a,a-t),ep=imin(v.eps,u.eps);
  windows.push([sub(center,ep),add(center,ep)]);B=Bmax(B,v.B,u.B);intPos.push({t:String(t),eps:str(ep),B:String(max(v.B,u.B))});
 }
 for(let t=1n;t<=a-2n;t++){
   const center=add(t,Q(1n,2n));if(cmp(center,sub(low,1n))<0)continue;
   const n1=t,n2=a-t-1n;if(n1<1n||n2<1n)continue;
   const v=coverHalfPositive(a,n1,Q(1n,128n*a)),u=coverHalfPositive(a,n2,Q(1n,128n*a));
   const ep=imin(v.eps?parseQ(v.eps):Q(1n,128n*a),u.eps?parseQ(u.eps):Q(1n,128n*a));
   windows.push([sub(center,ep),add(center,ep)]);
   B=Bmax(B,BigInt(v.M),BigInt(u.M),8n*C);
   halfPos.push({t:String(t),eps:str(ep),B:String(max(BigInt(v.M),BigInt(u.M)))});
 }
 let points=[low,high];
 for(let W of windows){for(let x of W)if(cmp(x,low)>0&&cmp(x,high)<0)points.push(x)}
 points.sort(cmp);points=points.filter((x,i)=>i===0||cmp(x,points[i-1])!==0);
 for(let i=0;i<points.length-1;i++){
  const l=points[i],r=points[i+1],mid=div(add(l,r),2n);
  if(windows.some(W=>cmp(mid,W[0])>=0&&cmp(mid,W[1])<=0))continue;
  let n=floor(mid),al=[sub(l,n),sub(r,n)];
  if(cmp(sub(mid,n),Q(1n,2n))>0){
    n=floor(sub(a,mid));al=[sub(sub(a,r),n),sub(sub(a,l),n)];
  }
  if(n===1n){const bx=Bmax(24n*a,floor(div(2n*C,sub(1n,mul(2n,al[1]))))+1n,ceil(div(P+2n,al[0])));B=max(B,bx);covers.push({n:String(n),alpha:al.map(str),charged:true,M:String(bx)});}
  else {const vc=coverCompact(a,n,al);for(let z of vc)B=max(B,BigInt(z.M));covers.push({n:String(n),alpha:al.map(str),intervals:vc})}
 }
 return {a:String(a),candidateB:String(B),components:{Bsmall:String(Bsmall),Bsquare:String(Bsquare),Ben:String(Ben),Bint:{B:String(Bint.B),pairs:String(Bint.pairs)},Bhalf:half.separatedHalfSortCutoff},intPositive:intPos,halfPositive:halfPos,compact:covers,halfBranches:half.branches,small:smallInfo};
}
function parseQ(s){let p=s.split("/").map(BigInt);return Q(p[0],p[1]||1n)}
