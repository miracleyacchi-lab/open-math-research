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
     const Rb=A-n,pp=d0/2n,ee=d0%2n,HminP=max(4n,ceil(Q(cc,Rb*(n+1n)))),HminS=2n;
     ge("pooled h minima",h,C(pp*HminP+ee*HminS));
     ge("pooled pair capacity",sc(E,2n),C(HminP*(cc+F)+3n*(Rb-1n)));
     if(ee)ge("pooled singleton capacity",E,C(HminS*(cc+F)));
     ge("pooled moment lengths",sc(E,F),C(cc*(cc+F)));
     ge("pooled aggregate capacity",Delta,C((pp+ee)*(cc+F)+3n*pp*(Rb-1n)));
   });
   if(A>=n+1n){
     const Rb=A-n,B0=3n*(Rb-1n),ee=d0%2n;
     for(const attachOnlyLow of ee?[false,true]:[false]){
     const ppool=(d0-(ee?(attachOnlyLow?1n:3n):0n))/2n;
     const mcapOld=min(ppool,(A-1n)*P),mcap=ppool;
     const sizes=new Set();for(let j=2n;j<=mcap;j*=2n)sizes.add(j.toString());
     if(mcap>=2n)sizes.add(mcap.toString());if(mcapOld>=2n)sizes.add(mcapOld.toString());
     for(const key of sizes){const m0=BigInt(key);
      alternative("n>=3 positive bridge groups m="+key+(attachOnlyLow?" odd all-high":"") ,()=>{
       if(m0>mcapOld||attachOnlyLow){gc("all high reserve stack",(A-1n)*f-2n*g);ge("all high selected eval",sc(E,2n*A-2n),sc(h,n+1n));}
       let groups=new Map();
       function emit(m,count){if(count>0n)groups.set(m,(groups.get(m)||0n)+count)}
       emit(m0,ppool/m0);emit(ppool%m0,ppool% m0?1n:0n);
       if(ee&&!attachOnlyLow)emit(1n,1n);
       let hsum=0n,allow=0n,count=ee;
       ge("bridge moment lengths",sc(E,F),C(cc*(cc+F)));
       for(const [m,quantity] of groups){
        let B,Hm;
        if(m===1n){B=B0;Hm=max(4n,ceil(Q(cc,Rb*(n+1n))));}
        else {
         const extra=m===2n?n+1n:2n*(n+1n);
         const B1=B0+Rb*extra,Lmin=extra+max(2n*(n+1n),ceil(Q(cc,Rb)));
         B=m*B0+(m-1n)*(P+Rb-1n)+Rb*((m-1n)*(n-1n)+2n);Hm=max(4n*m,ceil(Q(m*Lmin,n+1n)));
         ge("bridge "+m+" label caps",sc(E,2n*F),C((cc+B1+P*Lmin)*(cc+F)));
         ge("bridge "+m+" distinct common reserves",sc(E,F),C((cc+min(m-1n,4n)*(n+1n)*(A-1n))*(cc+F)));
        }
        ge("bridge "+m+" group capacity",sc(E,2n*m),C(Hm*(cc+F)+B));
        hsum+=quantity*Hm;allow+=quantity*B;count+=quantity;
       }
       if(ee){const Hs=2n;ge("bridge singleton capacity",E,C(Hs*(cc+F)));hsum+=Hs}
       ge("bridge aggregate h minima",h,C(hsum));
       ge("bridge aggregate capacity",Delta,C(count*(cc+F)+allow));
      });
     }
     }
   }
   if(A>=n+1n){
     const Rb=A-n,ee=d0%2n,e=d0-ee,m=e/2n,S=cc+F,s0=n+1n;
     for(const allHigh of [false,true])alternative("n>=3 pooled mixed moment boundary "+(allHigh?"all-high":"selected"),()=>{
       if(allHigh){gc("pooled boundary reserve stack",(A-1n)*f-2n*g);ge("pooled boundary all-high eval",sc(E,2n*A-2n),sc(h,n+1n));}
       else ge("pooled boundary selected labels",sc(K,2n*A-2n),plus(sc(h,2n*n+1n),n*d0));
       if(ee)ge("pooled boundary singleton",E,C(2n*S));
       const Hlo=ee?ps(h,sc(E,Q(1n,S))):h,Hup=ee?plus(Hlo,1n):h;
       ge("pooled boundary Q>=2",Hlo,C(2n*e));
       const Bmin=minus(ps(E,sc(Hup,Q(cc,e))),cc);
       let Jbr=m===1n?0n:s0-1n;
       ge("pooled boundary palettes",Bmin,C(min(m-1n,4n)*s0*(A-1n)));
       ge("pooled boundary pivot capacity",Bmin,plus(sc(Hup,Q((n-1n)*s0,m)),(m===1n?0n:n-1n)+Rb*Jbr));
       // Conservative uniform slack from exact balanced-run identity, b<=e.
       ge("pooled boundary aggregate slack",Delta,C(P*(m-1n)+m*(Rb*Jbr+2n*(Rb-1n))+e*(Rb-1n)+ee*(S-1n)));
     });
   }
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
   ge("chain demand",sc(plus(w,F),v),sc(plus(w,2n*v),m));ge("w>=v",w,C(v));
   const bb=bound,ll=logs.slice(),opts=[];
   function n1choice(label,fn){bound=bb;logs=ll.slice();try{fn();opts.push({label,b:bound,logs:logs.slice()})}
      catch(e){if(!String(e).includes("non-eventual gate"))throw e;}}
   n1choice("n1 opposite arrow",()=>{ge("groups",sc(z,m),sc(plus(w,F+m),k));ge("selected labels",sc(w,4n*m),plus(sc(plus(w,F+m),3n),2n*m));});
   const bcap=min(k,((2n*A-2n)*m-1n)/3n),sizes=new Set();
   for(let q=1n;q<=bcap;q*=2n)sizes.add(q.toString());if(bcap>=1n)sizes.add(bcap.toString());
   for(const key of sizes){const bm=BigInt(key),q=ceil(Q(k,bm));
     n1choice("n1 opposite arrow pooled "+key,()=>{
       ge("pooled extra groups",Delta,C(q*(m-1n)));
       ge("pooled selected labels",sc(w,(2n*A-2n)*m-3n*bm),C(3n*bm*F+3n*m+2n*bm*m));
     });
   }
   if(!opts.length)throw Error("no eventual n1 arrow branch");
   opts.sort((x,y)=>x.b<y.b?-1:x.b>y.b?1:0);[branch,bound,logs]=[opts[0].label,opts[0].b,opts[0].logs];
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
const groupedGCache=new Map();
function exactGroupedRowG(P,t,s){
 const key=P+"/"+t+"/"+s;if(groupedGCache.has(key))return groupedGCache.get(key);
 const Gmax=max(1n,ceil(Q(t+1n,P)),ceil(Q(t,t-P)));
 function pass(G){
  for(let u=0n;u<t;u+=gcd(P,t)){
    const z=s*(u+P*G),R=z/t,v=z%t;
    const cases=[[min(u,v),R+1n-s],[max(0n,u-v),R-s],[max(0n,v-u),R+1n],[t-u-max(0n,v-u),R]];
    if(cases.some(([c,r])=>c>0n&&(r<0n||r>s*G)))return false;
  }
  for(let v=0n;v<s;v++){
    const rA=(s-(t*v)%s)%s,U=(t*v+rA)/s,q=floor(Q(U-P*G,t)),w=U-P*G-t*q,r=v-s*q;
    if(r<0n||r>s*G||w>0n&&(r-s<0n||r-s>s*G))return false;
  }
  return true;
 }
 for(let G=1n;G<=Gmax;G++){if(pass(G)){groupedGCache.set(key,G);return G}}
 throw Error("exact grouped G analytic cap failed");
}
function groupedGate(P,tLo,tHi,En,Hn,T0){
 // Exact row-full A2 grouped literal; tLo/tHi integer conservative.
 const s=P+1n;
 if(tLo<=P)return false;
 for(let t=tLo;t<=tHi;t++){
   const G=exactGroupedRowG(P,t,s);
   const M=G,Creq=t*M,R=G*s*P;
   if(!ipp(is(En,ic(T0,R+s*Creq))))return false;
   if(!ipp(is(Hn,ic(T0,G+Creq))))return false;
   if(!ipp(is(ic(En,Q(t-P,s*P)),ic(T0,G+Creq))))return false;
 }
 return true;
}
function norm(a,n,Ial,M){
 const A=a-n,P=a-2n,g=n*P,F=(n+1n)*P,C=ceil(Q(a*P,4n))+1n,d=A-2n;
 const T0=I(0n,M===0n?0n:Q(1n,M));
 const s=id(ia(I(n),Ial),is(I(A),Ial));
 const epsUnit=ia(id(ic(ia(I(n),Ial),P),ia(ia(I(1n),s),ic(T0,P))),I(0n,1n));
 const ep=im(T0,epsUnit);
 const H=is(Ial,ep),Z=ia(is(I(1n),Ial),ep);
 const K=ia(im(Ial,s),ep),E=ia(im(Ial,s),im(T0,is(epsUnit,I(g)))),W=is(im(is(I(1n),Ial),s),ep),f=is(im(is(I(1n),ic(Ial,2n)),s),ic(ep,2n)),QQ=ia(im(is(I(1n),Ial),s),im(T0,is(I(F),epsUnit)));
 if(![H,Z,K,E,W].every(ipp))throw Error("nonpositive core");
 const Deltamax=ia(ia(I(1n),s),ic(T0,P));
 const Dold=ia(ic(H,F),I(0n,Deltamax[1]));
 const Dnew=ia(ic(is(I(1n),Ial),-g),im(epsUnit,is(ia(I(1n),s),ic(T0,g))));
 const Dn=I(imax(Dold[0],Dnew[0]),imin(Dold[1],Dnew[1]));
 if(cmp(Dn[0],Dn[1])>0)throw Error("empty normalized D interval");
 const rr=id(W,E),ZA=ia(im(H,rr),T0),ZA1=is(im(H,rr),T0);
 const tLo=floor(mul(F,id(H,E)[0])),tHi=floor(id(Dn,E)[1]);
 return {a,n,A,d,P,g,F,C,s,H,Z,K,E,W,f,QQ,T0,Dn,rr,ZA,ZA1,tLo,tHi,M,Ial,epsUnit};
}
function commonGate(N,basic=true){
 const {n,A,d,P,F,H,E,Z,T0}=N;
 if(cmp(is(E,ic(T0,(n+1n)*(d+1n)))[0],0n)<0)return false;
 if(!ipp(is(Z,ic(T0,ceil(Q(n-1n,d+1n))))))return false;
 if(basic&&cmp(is(E,ic(T0,F))[0],0n)<0)return false;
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
 let zlower=is(z0,pad)[0],Di=iabsmax(ia(is(N.H,z0),pad));
 if(N.Ial&&N.epsUnit){
   const alpha=N.Ial,ep=N.epsUnit;
   const numer=ia(ia(ic(is(I(1n),alpha),-N.g),im(ep,is(ia(I(1n),N.s),ic(im(alpha,N.s),k+2n)))),
                    im(im(ep,N.T0),is(I((k+1n)*N.g),ic(ep,k+2n))));
   const bracket=ia(id(numer,N.E),I(0n,1n));
   const zz=is(is(I(1n),ic(alpha,k+1n)),im(N.T0,ia(bracket,ep)));
   const DD=ia(is(ic(alpha,k+2n),I(1n)),im(N.T0,bracket));
   const Dzero=is(is(ic(alpha,k+2n),I(1n)),im(N.T0,ic(ep,k+2n)));
   const endpoint0=imin(iabsmax(is(N.H,z0)),iabsmax(Dzero));
   zlower=imax(zlower,zz[0]);Di=imin(Di,imax(endpoint0,iabsmax(DD)));
 }
 const L=imin(N.H[0],zlower);
 if(cmp(sub(L,N.T0[1]),mul(m+1n,Di))>0)return true;
 // Alternative exact per-deletion support from transposed shift slices.
 if(m>10000n)return false;
 let delta=is(z0,N.H);
 if(N.Ial&&N.epsUnit){
   const dx=ia(is(I(1n),ic(N.Ial,k+2n)),im(N.T0,ic(N.epsUnit,k+2n)));
   delta=I(imax(delta[0],dx[0]),imin(delta[1],dx[1]));
   if(cmp(delta[0],delta[1])>0)return false;
 }
 for(let t=0n;t<=m;t++){
   let S=is(z0,ic(N.T0,t)),df=is(delta,ic(N.T0,t));
   if(N.Ial&&N.epsUnit){
     const Sx=ia(is(I(1n),ic(N.Ial,k+1n)),im(N.T0,is(ic(N.epsUnit,k+1n),I(t))));
     const dx=ia(is(I(1n),ic(N.Ial,k+2n)),im(N.T0,is(ic(N.epsUnit,k+2n),I(t))));
     S=I(imax(S[0],Sx[0]),imin(S[1],Sx[1]));df=I(imax(df[0],dx[0]),imin(df[1],dx[1]));
     if(cmp(S[0],S[1])>0||cmp(df[0],df[1])>0)return false;
   }
   if(cmp(imin(N.H[0],S[0]),iabsmax(df))<=0)return false;
   if(t===0n)continue;
   if(cmp(df[1],0n)>0&&cmp(sub(N.H[0],N.T0[1]),mul(t+1n,df[1]))<=0)return false;
   if(cmp(df[0],0n)<0&&cmp(delta[1],0n)>0&&cmp(sub(S[0],N.T0[1]),mul(t+1n,imin(neg(df[0]),mul(t,N.T0[1]))))<=0)return false;
 }
 return true;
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
  const N=norm(a,n,al,M);if(!commonGate(N,ch[0]!=="roundedBig"&&ch[0]!=="typed"))return false;
  switch(ch[0]){
   case "roundedBig":{const ks=N.n===2n?2n:ceil(Q(N.P,N.d+1n));const xx=id(N.QQ,N.E);
     const u=ia(I(1n),id(ic(N.T0,N.g),N.E));
     const room=is(im(is(I(N.A),u),N.W),ia(ic(N.K,N.A+2n),im(u,ic(N.T0,N.F))));
     return ipp(is(xx,I(ks+1n)))&&ipp(room);}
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
 function attempt(M){
  const result=[],queue=[[al,0]];
  while(queue.length){
    const [J,dep]=queue.pop(),cands=branchNames(a,n,J);
    const ch=cands.find(c=>testBranch(a,n,J,M,c));
    if(ch){result.push({alpha:J.map(str),branch:ch.map(String),M:M.toString()});continue}
    if(dep>=maxDepth||result.length+queue.length>10000)return null;
    const mid=div(add(...J),2n);
    for(const u of [J[0],mid,J[1]]){
      const pt=[u,u];if(!branchNames(a,n,pt).some(c=>testBranch(a,n,pt,M,c)))return null;
    }
    queue.push([[mid,J[1]],dep+1],[[J[0],mid],dep+1]);
  }
  return result;
 }
 let low=0n,hi=1n,result;
 while(hi<=2n**120n){result=attempt(hi);if(result)break;low=hi;hi*=2n}
 if(!result)throw Error("uniform-cap compact arithmetic fail closed a="+a+" n="+n+" interval="+al.map(str));
 // Failure may be an algorithmic limitation, not monotone mathematical obstruction.
 // Keep a known successful upper cap and its exact covering at each step.
 while(hi-low>1n){const mid=(hi+low)/2n,R=attempt(mid);
    if(R){hi=mid;result=R}else low=mid;
 }
 return result;
}
function coverHalfPositive(a,n,eps){
 if(n===1n)return {n:"1",charged:true,M:(24n*a+4n*a*(a-2n)+8n).toString()};
 for(let j=0;j<50;j++){
  const al=[sub(Q(1n,2n),eps),Q(1n,2n)];
  try{if(raw3(norm(a,n,al,0n),true)){
    function good(M){try{return commonGate(norm(a,n,al,M))&&raw3(norm(a,n,al,M),true)}catch(e){return false}}
    let low=0n,hi=1n;
    while(!good(hi)){low=hi;hi*=2n;if(hi>2n**120n)throw Error("half finite")}
    while(hi-low>1n){const mid=(hi+low)/2n;if(good(mid))hi=mid;else low=mid}
    return {n:n.toString(),eps:str(eps),M:hi.toString()}
  }}catch(e){}
  eps=div(eps,2n);
 }
 throw Error("half limit gap a="+a+" n="+n);
}

/* GLOBAL fixed-min arithmetic cutoff compiler, candidate.
   Prepend exact half compiler V2 and compact interval compiler V6 tight floor error plus half V3.
   No rank computation. Numeric results require mathematical differential
   audit and actual accepted source scopes as recorded in accompanying notes.
*/
const Bmax=(...q)=>q.reduce((x,y)=>max(x,y),1n);
function shortB(a){const P=a-2n;return max(a,floor(Q(a*P*P-P,2n))+1n)}
function squareB(a){const s=(a-1n)/2n;return (a%2n===0n)?shortB(a):max(shortB(a),s+1n+2n*a*(s+1n)*(s+1n))}
function boundedH(a,n,H0,splus,smin=Q(n,a-n)){
 const A=a-n,P=a-2n,d=A-2n,F=(n+1n)*P,g=n*P;
 const M0=ceil(Q(n-1n,d+1n))+1n,Mmax=2n*M0-1n,Cmax=(n-1n)*Mmax,Bstar=Mmax+Cmax;
 let B=max(a+Mmax+H0,(H0+1n)*P);
 for(let h=1n;h<=H0;h++){
   const Elo=max(1n,ceil(mul(h,smin))),Ehi=floor(add(mul(h+1n,splus),2n));
   for(let E=Elo;E<=Ehi;E++){
      const K=E+g;
      let Dded,Mres;
      if(A===2n){
         const qlit=min(n,E+1n),labels=h*(n+1n),m=labels/qlit,rem=labels%qlit;
         Dded=m*(2n*n-qlit+2n)+(rem===0n?0n:rem===1n?n:2n*n-rem+2n);
         Mres=g-qlit;
      }else{
         const ell=min(E,d+1n),Ls=ceil(Q(P,ell));
         Dded=h*(n+1n)*Ls;Mres=g-d-1n;
      }
      const T0=max(ceil(Q(Dded,h)),1n+ceil(Q(E,Mres)));
      const WT=(T0+1n)*E-1n,Nt=ceil(Q(h*(WT+F),E));
      const Tspec=(n-1n)*(Nt-Dded);
      const Jup=max(M0-1n,ceil(Q((M0-1n)*Nt,h)));
      const Qreq=Jup+Bmax(Mmax,n-1n,ceil(Q(Tspec,E)));
      const c0=(n-1n)*M0;
      let Pord=max(WT,ceil(Q((Bstar-1n)*(h+E),c0-1n)));
      for(let kt=2n;kt<c0;kt++)Pord=min(Pord,max(ceil(Q(WT,kt)),ceil(Q((Bstar-1n)*(h+E),c0-kt))));
      const Preq=Nt+Pord;
      const TspecMin=(n-1n)*max(0n,ceil(Q(h*(T0*E+F),E))-Dded);
      const Bq=ceil(div(K+E*(Qreq+T0),smin)),Bp=h+M0*Preq;
      const Br=ceil(div((n-1n)*(h+M0*Nt)-K-TspecMin,sub(n-1n,splus)));
      const Bw=ceil(div((2n*d+1n)*K-h,sub(n,splus)));
      B=Bmax(B,Bq,Bp,Br,Bw,ceil(div(2n*K,smin)));
   }
 }
 return B;
}
function intPositive(a,n){
 const A=a-n,P=a-2n,g=n*P,F=(n+1n)*P,C=ceil(Q(a*P,4n))+1n,d=A-2n;
 const ks=n===2n?2n:ceil(Q(P,d+1n)),baseE0=Bmax(ceil(div(g,sub(A-1n,Q(1n,4n)))),(n+1n)*(d+1n)),delta=sub(A-1n,Q(g,baseE0));
 const ep=imin(div(delta,8n*A),Q(1n,4n*(ks+2n))),smin=Q(n,A),splus=div(add(n,ep),sub(A,ep));
 if(cmp(splus,n-1n)>=0)throw Error("positive integer aspect gate");
 const E0=Bmax(ceil(div(g,sub(A-1n,delta))),(n+1n)*(d+1n)),H0=ceil(div(E0,smin));
 const B=Bmax(ceil(div(C,ep)),ceil(div(8n*A*F,delta)),A*(g+a+1n),2n*(ceil(Q(n-1n,d+1n))+1n),boundedH(a,n,H0,splus,smin));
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
      if(M>0n&&sp<Bb)D=min(D,1n+ceil(Q(e/A,t*t*(t-1n))));
      if(M===0n&&sp<Bb&&sp>=A-1n)D=min(D,1n+ceil(Q(e/A,t*(t-1n)*(t-1n))));
      // A=2 zero leading: row intersections handled by larger alternative pool.
      if(M===0n&&sp<A-1n){
        const h=A-1n-sp,J=A*h;
        const old=Bmax(D,1n+ceil(Q(J,A)),1n+ceil(Q(e+A,t)));
        const star=Bmax(ceil(Q(A,t))+2n,min(2n+ceil(Q(J,sp)),ceil(Q(A,t))+2n*h+2n));
        D=min(old,star);
        // D=4 explicit validated allocation for t2,A5,s'=2 only.
        if(t===2n&&A===5n&&sp===2n)D=min(D,4n);
        let Dr=t===2n?Bmax(3n,h+1n+h%2n,1n+ceil(Q(A-1n,2n))):Bmax(3n,h+1n,1n+ceil(Q(A-1n,t*(t-1n))));
        if(t===2n&&Dr%2n===0n)Dr++;
        D=min(D,Dr);
      }
      const p=A*D,q=t*D,pool=D;
      const bmin=Bmax(Bbase,s*(t*t*pool+1n)),cmin=Bmax(Bbase,sp*(A*A*pool+1n));
      const rmin=M<a?max(1n,floor(Q(-G,a-M))+1n):1n;
      const base=Bmax(bmin,ceil(Q(A*cmin+s-sp,t)),ceil(Q(s+rmin,t)));
      // Every compatible residue class has first b0<base+p and c0<=ceil((t*(base+p)+sp-s)/A).
      const bu=base+p,cu=ceil(Q(t*bu+sp-s,A)),ru=t*bu-s;
      const E0=max(0n,ceil(Q((a-M)*ru+G,A*t)));
      const mu=M===0n?1n:sp<Bb?D*min(M,t):D*max(s>Cb?t:0n,sp>Bb?A:0n);
      function stepBound(est){
        if(M!==0n)return ceil(Q(est,mu));
        if(sp>=A-1n){const m0=s===Cb?D:min(D,Cb);return ceil(Q(est,m0));}
        return est;
      }
      const steps=stepBound(E0);
      let line=min(bu+steps*p,cu+steps*q)+1n;
      if(M===0n) {
        const delta0=Q(a*s*sp,A*t),ss=s+1n,spp=sp+1n;
        // Already oriented s>=Cb; shifted s+1 cannot create opposite deficiency.
        const eprime=A*max(0n,Bb-spp);
        const Dp=eprime===0n?1n:min(1n+ceil(Q(eprime,t)),1n+ceil(Q(eprime/A,t*t*(t-1n))));
        const pp=A*Dp,qp=t*Dp;
        const mup=spp<Bb?Dp*t:Dp*max(ss>Cb?t:0n,spp>Bb?A:0n);
        const bceil=floor(div(sub(mul(A,delta0),sp-s+A*P),a))+1n;
        const bprime=Bmax(Bbase,ss*(t*t*Dp+1n),ceil(Q(A*max(Bbase,spp*(A*A*Dp+1n))+s-sp,t)),ceil(Q(s+2n,t)),bceil);
        const up=bprime+pp,vp=ceil(Q(t*up+sp-s,A));
        const testBases=[base,max(base,up)];
        for(const btest of testBases){
          if(btest<up)continue;
          const ub=btest+p,vb=ceil(Q(t*ub+sp-s,A));
          const k=(btest-up)/pp;
          const prev=max(0n,floor(sub(P+up+vp-k*mup,delta0)));
          const improved=max(0n,floor(div(add(sub(P+ub+vb,delta0),prev),2n)));
          const direct=max(0n,ceil(sub(P+ub+vb,delta0)));
          const st=stepBound(min(improved,direct));
          const candidate=min(ub+st*p,vb+st*q)+1n;
          line=min(line,candidate);
        }
      }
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
   const v=coverHalfPositive(a,n1,Q(1n,8n*a)),u=coverHalfPositive(a,n2,Q(1n,8n*a));
   const ep=imin(v.eps?parseQ(v.eps):Q(1n,8n*a),u.eps?parseQ(u.eps):Q(1n,8n*a));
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

/* Explicit on-demand arithmetic candidates only; no automatic sweep. */
if(typeof process!=="undefined"&&Array.isArray(process.argv)&&process.argv.length>2){
 for(const arg of process.argv.slice(2)){
  if(!/^[0-9]+$/.test(arg)||BigInt(arg)<7n||BigInt(arg)>160n)throw Error("a must be integer 7..160");
  console.log(JSON.stringify(globalCandidate(BigInt(arg))));
 }
}
