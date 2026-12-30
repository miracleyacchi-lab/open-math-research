/* Exact rational threshold calculator for affine separated half offsets.
   No tangent rank computation. Candidate finite-gate arithmetic only.
   Input integers: a,n,f,d0; A=a-n, rho=(2A-1)/(2n+1)>2.
   Returns a sufficient K/c_sort cutoff, or a proof of eventual infeasibility.
   Requires the mathematical gate differentials audited separately.
*/
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){let t=a%b;a=b;b=t}return a||1n}
function Q(x,y=1n){x=BigInt(x);y=BigInt(y);if(!y)throw Error("zero denominator");if(y<0n){x=-x;y=-y}const g=gcd(x,y);return [x/g,y/g]}
const rat=x=>Array.isArray(x)?x:Q(x);
function add(a,b){a=rat(a);b=rat(b);return Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1])}
const neg=a=>{a=rat(a);return [-a[0],a[1]]};
const sub=(a,b)=>add(a,neg(b));
function mul(a,b){a=rat(a);b=rat(b);return Q(a[0]*b[0],a[1]*b[1])}
function div(a,b){b=rat(b);return mul(a,Q(b[1],b[0]))}
const cmp=(a,b)=>{const q=sub(a,b);return q[0]>0n?1:q[0]<0n?-1:0};
function floor(a){a=rat(a);const [n,d]=a;return n>=0n?n/d:-((-n+d-1n)/d)}
const ceil=a=>-floor(neg(a));
const max=(a,b)=>a>b?a:b;
const min=(a,b)=>a<b?a:b;
const str=a=>{a=rat(a);return a[0].toString()+(a[1]===1n?"":"/"+a[1])};
function trim(a){a=a.slice();while(a.length>1&&!a[a.length-1][0])a.pop();return a}
const C=x=>[rat(x)], X=[Q(0),Q(1)];
function pa(a,b){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||Q(0),b[i]||Q(0))))}
const ps=(a,b)=>pa(a,b.map(neg));
const sc=(a,c)=>trim(a.map(x=>mul(x,c)));
function pm(a,b){let z=Array.from({length:a.length+b.length-1},()=>Q(0));for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)z[i+j]=add(z[i+j],mul(a[i],b[j]));return trim(z)}
const sq=a=>pm(a,a);
const plus=(a,b)=>pa(a,C(b)), minus=(a,b)=>ps(a,C(b));
const signLead=p=>cmp(trim(p).at(-1),0n);
function rootBound(p){p=trim(p);if(p.length===1)return 1n;const lead=p.at(-1);let z=Q(0);for(let i=0;i<p.length-1;i++){let u=div(p[i],lead);if(u[0]<0)u=neg(u);if(cmp(u,z)>0)z=u}return floor(add(z,1n))+1n}

/* Exact sufficient polynomial tail positivity via Taylor shift. */
function chooseInt(n,k){let z=1n;for(let j=1;j<=k;j++)z=z*BigInt(n-j+1)/BigInt(j);return z}
function positiveTailBound(p,strict=true){
 p=trim(p);
 const lead=signLead(p);if(lead<0||lead===0&&strict)throw Error("invalid positivity tail");
 function good(M){
   const m=Q(M);for(let k=0;k<p.length;k++){
     let v=Q(0),pow=Q(1);
     for(let i=k;i<p.length;i++){v=add(v,mul(mul(p[i],chooseInt(i,k)),pow));pow=mul(pow,m)}
     if(cmp(v,0n)<0||(k===0&&strict&&cmp(v,0n)===0))return false;
   }return true;
 }
 if(good(1n))return 1n;
 let low=1n,hi=2n;while(!good(hi)){low=hi;hi*=2n}
 while(hi-low>1n){let mid=(hi+low)/2n;if(good(mid))hi=mid;else low=mid}
 return hi;
}
function compiler(a0,n0,f0,d00){
 const a=BigInt(a0),n=BigInt(n0),A=a-n,f=BigInt(f0),d0=BigInt(d00),u=2n*A-1n,v0=2n*n+1n,rho=Q(u,v0);
 if(a<7n||n<1n||A<2n||(cmp(rho,2n)<=0&&!(cmp(rho,1n)===0&&n>=3n&&A===n+1n&&f>0n)))throw Error("outside smaller separated half scope");
 const P=a-2n,g=n*P,F=(n+1n)*P,b0=n*(A-1n),g1=n*(n-1n);
 const K=X,c=plus(sc(K,2n),f),r=plus(sc(K,u),A*f),b=sc(plus(sc(r,2n),d0),Q(1n,v0)),h=ps(r,sc(b,n)),z=plus(h,d0);
 const E=minus(K,g),w=plus(K,f),Rstar=minus(K,b0),Delta=ps(sc(E,d0),sc(h,F+g+f)),Dtan=plus(pa(b,c),P);
 let bound=1n, logs=[], branch="";
 function gate(name,p,strict=true){p=trim(p);let s=signLead(p);if(s<0||s===0&&strict)throw Error("non-eventual gate "+name+" polynomial "+p.map(str));let b=s===0?1n:positiveTailBound(p,strict);bound=max(bound,b);logs.push({name,poly:p.map(str),strict,k:b.toString()})}
 function gt(name,L,R){gate(name,ps(L,R))}
 function ge(name,L,R){gate(name,ps(L,R),false)}
 function gc(name,x,strict=false){gate(name,C(x),strict)}
 function rootGt(name,L,R,c=1n){gt(name+"/lhs+",L,C(0n));gt(name+"/square",sq(L),sc(R,mul(c,c)))}
 function ceilRatio(name,L,R){
    const p=trim(L),q=trim(R); if(p.length>2||q.length!==2)throw Error("ceilRatio affine");
    const l=div(p.length===2?p[1]:Q(0),q[1]);
    let d=ceil(l); if(cmp(l,d)===0&&signLead(ps(p,sc(q,d)))>0)d++;
    gt(name+"/den",R,C(0n));gt(name+"/lower",L,sc(R,d-1n));ge(name+"/upper",sc(R,d),L);return d;
 }
 // Feasible affine lattice and eventual floor sign.
 if((2n*A*f+d0)%gcd(2n*u,v0)!==0n) return {a:a.toString(),n:n.toString(),f:f.toString(),d0:d0.toString(),branch:"no integer lattice"};
 const Dgap=ps(Dtan,Delta);
 if(signLead(Delta)<0||signLead(Dgap)<=0){
    const badLower=signLead(Delta)<0,p=badLower?Delta:Dgap,bx=positiveTailBound(sc(p,-1n),badLower);
    return {a:a.toString(),n:n.toString(),f:f.toString(),d0:d0.toString(),branch:"eventually no true floor",K:bx.toString(),cSort:(2n*bx+f).toString()};
 }
 ge("Delta",Delta,C(0n));gt("strict Slack",Dtan,Delta);
 for(const [name,L] of [["b",b],["c",c]])ge(name,L,C(a));
 gt("h",h,C(0n));gt("z",z,C(0n));gt("E",E,C(0n));gt("w",w,C(0n));
 const s=-f;
 // Shared low-rank finite gate function, source count m0 affine, q constant.
 function lowRanks(m0,q,loss){
   const p=2n*g1-1n,cL=(n-1n)*(n-1n),mL=p+2n,
         KL=ceil(mul(g1,cmp(Q(loss,cL),1n)>0?Q(loss,cL):Q(1)));
   ge("low/count/outside",m0,C(p+mL));ge("low/count/q",m0,C(q+p));
   gt("low/small penalty",minus(Rstar,mL-1n),C((g1+loss)*mL));
   gt("low/rank-one penalty",minus(Rstar,1n),C(3n*(g1+loss)));
   ge("low/small k",minus(ps(m0,Rstar),ceil(Q(q*KL,g1))),C(add(q,Q(loss*q,cL))));
 }
 function chainInject(m,q,loss){
   const d=plus(ps(h,m),q);gt("chain d",d,C(0n));ge("chain remain",minus(m,q),C(1n));
   ge("chain ceil/floor conservative",pm(w,d),sc(pa(minus(m,q),sc(d,2n)),loss));
 }
 function negGap(mmin,loss){
    const den=minus(K,2n*loss+b0);gt("q0 den",den,C(0n));ge("q0>=2",K,C(2n*loss+2n*b0));
    ge("mmin>=q0",sc(mmin,b0),minus(K,2n*loss));
    // L = mmin(1-b0/den)-h, represented Lnum/den.
    const Lnum=ps(pm(ps(mmin,h),den),sc(mmin,b0));
    gt("negative Gap delta coef",pa(pm(ps(h,K),den),Lnum),C(0n));
    gt("negative Gap lower",pa(sc(pm(h,den),loss),pm(plus(K,loss),Lnum)),C(0n));
 }
 function posGap(mmin){
    const den=minus(K,b0);gt("q0 den",den,C(0n));ge("q0>=2",K,C(2n*b0)); ge("mmin>=q0",sc(mmin,b0),K);
    const Lnum=ps(pm(ps(mmin,h),den),sc(mmin,b0));
    gt("positive h>K",h,K);gt("positive L>f",Lnum,sc(den,f));gt("positive delta<0 Gap",pm(Lnum,minus(K,f)),sc(pm(h,den),f));
 }
 function hermiteCaps(V,t){
    ge("active E",E,C(F));gc("t>=3P",t-3n*P);ge("Fourier labels",sc(V,2n*A-3n),sc(h,3n));gc("S labels",(g-1n)*(2n*A-3n)-2n*(t+1n));
 }
 function clustered(loss){
   const gp=g-loss,dh=gp===0n?0n:ceilRatio("Dh",sc(h,gp),E),t=d0-dh,m0=plus(h,dh-1n);
   gc("Dh>=0",dh);gc("t>=3P",t-3n*P);ge("E>=F",E,C(F));ge("beta>=3",sc(h,n+1n),sc(E,3n));gt("K>2s",K,C(2n*loss));
   if(gp===0n){ge("active h",h,C(2n));return}
   if(dh>=(loss===0n?10n:9n)){ge("omission midpoint",w,C(gp*(dh+2n)));return}
   if(loss===0n||dh<1n)throw Error("cluster branch outside finite gate");
   gc("small gprime cap",n*(A-n-1n)-gp);ge("ordinary holes",minus(K,2n*loss),C(gp));
   ge("triple reserve partners",minus(m0,2n*loss*dh),C(2n*n+1n));
   ge("ordinary Hall",minus(sc(m0,gp),loss*dh),C(dh*gp*(dh-1n)));
 }
 if(n>=3n&&f<0n){
   branch="n>=3 negative robust";
   gt("K>2s",K,C(2n*s));
   const pL=2n*g1-1n,pH=2n*F-1n,q=max(1n,d0+4n*a*s+1n);
   negGap(minus(z,pH+pL),s);chainInject(z,q,s);
   ge("complement Kdim",pa(sc(h,F),Delta),sc(Rstar,pH));
   ge("complement q/p count",z,C(pH+q+pL+4n));
   lowRanks(minus(z,pH),q,s); // corrected below: low coefficient support still z (see separate last gate)
   const cL=(n-1n)*(n-1n),KL=ceil(mul(g1,cmp(Q(s,cL),1n)>0?Q(s,cL):Q(1)));
   // lowRanks used m0=z-pH for small-k both support/rows; stronger than source, valid eventual.
   const L=(n+1n)*(A-1n),cH=n*(A-1n),C0=4n*(n-1n),
      lmin=max(1n,ceil(Q((F-L)*C0,F-1n))),mH=2n*(C0+lmin+1n),KH=ceil(mul(F,cmp(Q(s,cH),1n)>0?Q(s,cH):Q(1)));
   ge("good sources mean",sc(z,2n),h);ge("good sources count",z,C(2n*max(pH,q)));
   ge("zero-free high count",z,C((n-1n)*mH+pH));
   gt("small high rank",minus(Rstar,mH-1n),C((F+s)*mH));
   gt("large high lmin",minus(Rstar,lmin),C(2n*(F+s)));
   ge("high small k",minus(ps(h,Rstar),ceil(Q(q*KH,F))+C0),C(add(q,Q(s*q,cH))));
 }else if(n>=3n&&f>0n){
   branch="n>=3 positive dual-arrow";
   const cc=g+f;
   gt("K>Af",K,C(A*f));gc("extra cluster count",d0-2n);
   const bbase=bound,lbase=logs.slice(),choices=[],failures=[];
   function alternative(label,check){
     bound=bbase;logs=lbase.slice();
     try{check();choices.push({label,b:bound,logs:logs.slice()})}catch(e){
       if(!String(e).includes("non-eventual gate"))throw e;
       failures.push(String(e));
     }
   }
   alternative("n>=3 positive dual-arrow",()=>{
     ge("Dmin>=2",h,C(3n*d0));ge("arrow capacity",sc(E,d0),sc(plus(h,d0),cc+F));
     ge("arrow pairs",sc(minus(h,d0),(A-n)*(n+1n)),C(cc*d0));
   });
   if(A>=n+1n)alternative("n>=3 positive pooled",()=>{
     const Rb=A-n,pp=d0/2n,ee=d0%2n,HminP=max(4n,ceil(Q(cc,Rb*(n+1n)))),HminS=max(2n,ceil(Q(cc,Rb*(n+1n))));
     ge("pooled h minima",h,C(pp*HminP+ee*HminS));
     ge("pooled pair capacity",sc(E,2n),C(HminP*(cc+F)+3n*(Rb-1n)));
     if(ee)ge("pooled singleton capacity",E,C(HminS*(cc+F)));
     ge("pooled moment lengths",sc(E,F),C(cc*(cc+F)));
     ge("pooled aggregate capacity",Delta,C((pp+ee)*(cc+F)+3n*pp*(Rb-1n)));
   });
   if(!choices.length)throw Error("No eventual positive branch: "+failures.join("; "));
   choices.sort((x,y)=>x.b<y.b?-1:x.b>y.b?1:0);
   [branch,bound,logs]=[choices[0].label,choices[0].b,choices[0].logs];
 }else if(n>=2n&&f===0n){branch="f0 clustered";clustered(0n)}
 else if(n===1n&&f>=4n-a){branch="n1 prior charged";ge("c>=24a",c,C(24n*a));ge("f_old>=2",minus(c,f),C(2n*(P+2n)))}
 else if(n===1n&&s===g-1n){
   branch="n1 disjoint omissions";gt("K>2s",K,C(2n*s));const dh=ceilRatio("D",h,E),m0=plus(h,dh-1n),q=d0-dh+1n,G=minus(K,2n*s);
   gt("G",G,C(0));ge("omission min",m0,sc(G,dh-1n));ge("omission max",minus(sc(G,dh+1n),2n),m0);
   gc("q>=5",q-5n);gt("q<h",h,C(q));ge("invisible",Delta,C(s*(dh-1n)));ge("small m",E,C(F+1n));ge("middle m",sc(E,q-4n),C(F*(q+1n)));
 }else if(n===1n&&d0>=0n){
   branch="n1 direct lines";gt("K>2s",K,C(2n*s));const v=s-g;
   gc("v>=0",v);
   if(v<F){const al=F-v;gc("d0>2alpha",d0-2n*al,true);ge("exact pairwise finite E",E,C(max(F,d0+ceil(Q(2n*al*d0,d0-2n*al)))))}
 }else if(n===1n){
   branch="n1 opposite arrow";gt("K>2s",K,C(2n*s));const v=s-g,m=v-F,k=-d0;gc("m>0",m,true);
   ge("groups",sc(z,m),sc(plus(w,F+m),k));ge("chain demand",sc(plus(w,F),v),sc(plus(w,2n*v),m));ge("selected labels",sc(w,4n*m),plus(sc(plus(w,F+m),3n),2n*m));ge("w>=v",w,C(v));
 }else if(n===2n&&f>0n){
   branch="n2 positive";gt("K>Af",K,C(A*f));const da=ceilRatio("Da",sc(h,g+f),E),m0=plus(h,da-1n),t=d0-da,q=da;
   gc("Da>0",da,true);hermiteCaps(E,t);lowRanks(m0,q,0n);posGap(minus(m0,3n));
 }else if(n===2n&&s<=g){
   branch="n2 clustered negative";clustered(s);
 }else if(n===2n&&d0<0n){
   branch="n2 opposite negative";gt("K>2s",K,C(2n*s));const v=s-g;gc("v>F",v-F,true);const da=ceilRatio("Da",sc(h,g-s),E),m0=plus(h,da-1n),za=plus(h,da),t=d0-da,q=max(1n,da+4n*a*s+1n),V=minus(E,s);
   gt("V>0",V,C(0));hermiteCaps(V,t);lowRanks(m0,q,s);negGap(minus(m0,3n),s);chainInject(za,q,s);ge("visible room",Delta,C((t+1n)*s));gc("local donor count",t-floor(mul(rho,F)));
   const eta=div(sub(rho,2n),2n),Lv=F-3n;
   ge("visible ratio lower",h,sc(V,add(2n,eta)));ge("visible ratio upper",sc(V,a),h);
   for(let dd=t;dd<=t+1n;dd++){
     const c0=dd-1n-F;gc("local d-1>F",c0,true);ge("local V>=d",V,C(dd));
     ge("local small",sc(V,c0),C(2n*dd*F));rootGt("local middle",sc(V,Q(c0,2n)),sc(h,F),dd);rootGt("local m1.5",sc(V,sub(Q(F,2n),Q(3n,2n))),sc(h,F),dd);rootGt("local m2",sc(V,mul(F,eta)),sc(h,F),dd);rootGt("local saturation",sc(V,eta),sc(h,F),mul(dd,add(Q(1n,F),Q(1n,Lv-1n))));
   }
 }else if(n===2n){
   gt("K>2s",K,C(2n*s));const v=s-g,alpha=F-v,C1=F+v,Cint=v*(3n+v);gc("s>g",v,true);
   if(d0===0n){
      branch="n2 zero other";
      if(v===F){return {branch:"perfect via prior upper",K:bound.toString(),cSort:(2n*bound+f).toString(),logs}}
      gc("v>F",v-F,true);const m1=ceil(Q(Cint,v-F))+1n;
      ge("unisolvence",minus(z,27n),C(F*m1));gt("zero-free",z,C(3n*m1));ge("clusters",z,C(30n));
   }else if(v>=F||signLead(minus(Delta,d0*(v+1n)))>=0){
      branch="n2 large-room";
      const G=minus(w,1n);ge("G>=1",G,C(1));ge("h>=2",h,C(2));
      if(v<F){ge("room",Delta,C(d0*(v+1n)));ge("G>=F",G,C(F));gt("h/G>2",h,sc(G,2n));const mm=ceil(mul(3n,rho))+2n;ge("beta bound",sc(G,mm),sc(h,3n));gt("conflict swap",h,C(5n*(2n*P-1n)*mm+3n))}
   }else{
      branch="n2 tiny-room";gc("alpha>0",alpha,true);gc("d0>alpha",d0-alpha,true);
      gt("tiny room",C(d0*(v+1n)),Delta);ge("h>=2w",h,sc(w,2n));ge("h<=aw",sc(w,a),h);ge("z>=w",z,w);ge("z<=2aw",sc(w,2n*a),z);ge("w>=4v",w,C(4n*v));
      const m1=ceil(Q(d0*(3n+v+C1)+Cint+1n,d0-alpha))+1n;
      ge("unisolvence",minus(z,27n),C(F*m1));ge("zero-free",minus(z,3n*m1),C(d0));gt("bounded m rank",E,C((F+v+1n)*m1));ge("clusters",z,C(30n));
      rootGt("middle penalty",minus(sc(w,Q(d0-alpha,2n)),d0*(3n+v)+Cint),sc(h,C1),d0);
      rootGt("near h penalty",minus(sc(w,Q(alpha,4n)),d0*(3n+2n*v)+Cint),sc(h,C1),d0);
      const Ck=4n*a*C1+12n*a,M=ceil(Q(d0*(v+Ck)+Cint+1n,alpha));
      ge("m>=w",minus(h,M),w);ge("good k penalty",minus(ps(h,E),M+6n),sc(w,Q(1n,3n)));gt("small Sc",sc(w,Q(1n,4n)),C(v+d0*Ck));ge("good donors",sc(z,Q(1n,2n)),C(d0+1n));
      const c0=2n*(A-1n),wideLoss=cmp(Q(1n,8n),Q(c0,8n*v))<=0?Q(1n,8n):Q(c0,8n*v);
      gt("zero Sc",sc(w,wideLoss),C(d0*Ck));
      const xi=Q(1n,8n*a*v),Z0=ceil(div(6n,xi)),Cp=v*(Z0+v)+v;
      gt("two cluster quantile",sc(z,mul(xi,Q(1n,2n))),C(3));gt("joint pair penalty",sc(minus(h,M),Q(3n,4n)),C(v*(d0+M)+Cp+d0*Ck));
   }
 } else throw Error("missing branch");
 const cSort=2n*bound+f;
 return {a:a.toString(),n:n.toString(),f:f.toString(),d0:d0.toString(),branch,K:bound.toString(),cSort:cSort.toString(),logs};
}

/* Exact finite offset enumeration and exclusion of all outside-slope pairs.
   This bounds ONLY the separated half affine residual after accepted absolute
   positive/charged thresholds apply in both orientations. It does not compute a
   global B_a. Run a fixed a on demand; no tangent matrices. */
function compileSeparatedHalf(a0){
 const a=BigInt(a0),P=a-2n,C0=a*P+a+1n;
 let Kmax=1n,cmax=1n,records=[],outside=[],branches={};
 for(let n=1n;n<a-1n;n++){
   const A=a-n,u=2n*A-1n,v0=2n*n+1n,rho=Q(u,v0);
   if(cmp(rho,2n)<=0)continue;
   const g=n*P,F=(n+1n)*P;
   const B=n===1n?4n-a:ceil(Q(3n*g,A-2n));
   const Bopp=n===1n?3n*(A-1n)*P:ceil(Q(3n*(A-1n)*P,n-1n));
   const flo=-2n*C0-max(Bopp,0n),fhi=B-1n;
   const dlo=1n-Bopp,dhi=(a-1n)*(2n*C0+max(B,0n));
   // Exact per-f outside exclusion: monotone in d0 once K is large.
   let Kout=1n,cout=1n,outerLow=0n,outerHigh=0n;
   for(let f=flo;f<=fhi;f++){
     const T=F+g+f,loEdge=mul(rho,T),hiEdge=add(loEdge,mul(2n,add(rho,1n)));
     let kf=max(1n,floor(add(sub(g,Q(n*T,v0)),Q(1n,v0)))+1n);
     // d0 below ceil(loEdge) or above floor(hiEdge): test nearest available endpoint.
     const dl=min(dhi,ceil(loEdge)-1n);
     if(dl>=dlo){const slope=sub(dl,loEdge),Hc=Q(A*f-n*dl,v0),dc=sub(-dl*g,mul(Hc,T));
       if(cmp(slope,0n)>=0)throw Error("outside lower slope");
       kf=max(kf,floor(div(dc,neg(slope)))+1n);outerLow++;
     }
     const dh=max(dlo,floor(hiEdge)+1n);
     if(dh<=dhi){const slope=sub(dh,hiEdge),Hc=Q(A*f-n*dh,v0),dc=sub(-dh*g,mul(Hc,T)),dtc=add(Q(2n*A*f+dh,v0),f+P);
       if(cmp(slope,0n)<=0)throw Error("outside upper slope");
       kf=max(kf,ceil(div(sub(dtc,dc),slope)));outerHigh++;
     }
     Kout=max(Kout,kf);cout=max(cout,2n*kf+f);
   }
   Kmax=max(Kmax,Kout);cmax=max(cmax,cout);
   outside.push({n:n.toString(),flo:flo.toString(),fhi:fhi.toString(),dlo:dlo.toString(),dhi:dhi.toString(),Kout:Kout.toString(),cSort:cout.toString(),outerLow:outerLow.toString(),outerHigh:outerHigh.toString()});
   for(let f=flo;f<=fhi;f++){
     const T=F+g+f;
     const low=max(dlo,ceil(mul(rho,T)));
     const high=min(dhi,floor(add(mul(rho,T),mul(2n,add(rho,1n)))));
     for(let d0=low;d0<=high;d0++){
       const out=compiler(a,n,f,d0);
       branches[out.branch]=(branches[out.branch]||0)+1;
       if(out.K!==undefined){Kmax=max(Kmax,BigInt(out.K));cmax=max(cmax,BigInt(out.cSort))}
       records.push({n:n.toString(),f:f.toString(),d0:d0.toString(),branch:out.branch,K:out.K,cSort:out.cSort});
     }
   }
 }
 return {a:a.toString(),Kmax:Kmax.toString(),separatedHalfSortCutoff:cmax.toString(),outside,branches,records};
}
