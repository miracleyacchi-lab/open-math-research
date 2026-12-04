function audit(){
 const c={trees:0,bruteAssignments:0,dpStates:0,exactOptima:0,smallWidth:0,largeWidth:0,cutTrials:0,cutFeasible:0,antichainChecks:0,approximationChecks:0,anchorChecks:0,signedCoefficients:0,basisPathChecks:0,localPrimeTrees:0,localNormChecks:0,denseControls:0,aggregateChecks:0};
 let seed=10522026120419n;
 const rand=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number((seed>>7n)%BigInt(n))};
 const sum=a=>a.reduce((s,v)=>s+v,0n),prod=a=>a.reduce((s,v)=>s*v,1n),abs=x=>x<0n?-x:x,max=(x,y)=>x>y?x:y,min=(x,y)=>x<y?x:y,mod=(x,n)=>(x%n+n)%n,ck=(x,s)=>{if(!x)throw Error(s)},pow=(b,k)=>BigInt(b)**BigInt(k);
 function shape(pa,b,t,beta){
   const N=pa.length,ch=Array.from({length:N},()=>[]),H=[],I=[],p=[];
   for(let i=1;i<N;i++)ch[pa[i]].push(i);
   b=b.map(BigInt);t=t.map(BigInt);beta=BigInt(beta);
   for(let i=N-1;i>=0;i--){
     H[i]=b[i]+sum(ch[i].map(j=>H[j]));I[i]=1n+prod(ch[i].map(j=>I[j]));
     p[i]=pow(beta,b[i])*pow(7n-beta,t[i])*prod(ch[i].map(j=>p[j]))-1n;
   }
   let chosen=new Set(ch.filter(x=>x.length).map(x=>x[0])),paths=[];
   for(let i=0;i<N;i++)if(!chosen.has(i)){let path=[];for(let j=i;j!==undefined;j=ch[j][0])path.push(j);paths.push(path)}
   return {N,ch,b,t,beta,H,I,p,paths};
 }
 function antichain(f,e){
   const P=[],M=[];
   for(let i=f.N-1;i>=0;i--){P[i]=max(e[i],sum(f.ch[i].map(j=>P[j])));M[i]=max(-e[i],sum(f.ch[i].map(j=>M[j])))}
   return P[0]+M[0];
 }
 function jsFromResidues(f,n,q,e){
   let j=e.map((x,i)=>(q*f.b[i]+sum(f.ch[i].map(k=>e[k]))-x)/n);
   if(!e.every((x,i)=>(q*f.b[i]+sum(f.ch[i].map(k=>e[k]))-x)%n===0n))throw Error("integral residues");
   return j;
 }
 function idealRange(f,n,q,j){
   let lo=[],hi=[];
   for(let i=f.N-1;i>=0;i--){let w=q*f.b[i]-n*j[i];lo[i]=min(0n,w+sum(f.ch[i].map(k=>lo[k])));hi[i]=max(0n,w+sum(f.ch[i].map(k=>hi[k])))}
   return hi[0]-lo[0];
 }
 function candidateCuts(f,n,q){
   let r=f.H.map(x=>mod(q*x,n)),cuts=[...new Set([0n,...r])],best=null;
   for(let z of cuts){
     c.cutTrials++;
     let e=r.map(x=>z>0n&&x>=z?x-n:x),j=jsFromResidues(f,n,q,e);
     if(j.some(x=>x<0n))continue;c.cutFeasible++;
     let D=antichain(f,e);ck(D===idealRange(f,n,q,j),"antichain identity");c.antichainChecks++;
     if(best===null||D<best)best=D;
   }
   return best;
 }
 function boundedLifts(f,n,q){
   let floor=f.H.map(x=>q*x%n),D0=antichain(f,floor);
   let opts=f.H.map(H=>{
     const r=mod(q*H,n),a=[];
     for(let e=r;e<=D0;e+=n)if(e<=q*H)a.push(e);
     for(let e=r-n;e>=-D0;e-=n)if(e<=q*H)a.push(e);
     return a;
   });
   return {D0,opts};
 }
 function brute(f,n,q,D0,opts){
   let best=D0,e=Array(f.N).fill(0n);
   function visit(i){
     if(i===f.N){c.bruteAssignments++;if(jsFromResidues(f,n,q,e).some(x=>x<0n))return;best=min(best,antichain(f,e));return}
     for(let a of opts[i]){e[i]=a;visit(i+1)}
   }visit(0);return best;
 }
 function dp(f,n,q,D0,opts){
   const states=[];
   for(let i=f.N-1;i>=0;i--){
     let agg=[{E:0n,P:0n,M:0n}];
     for(const v of f.ch[i]){
       const next=[];
       for(const a of agg)for(const b of states[v]){
         let P=a.P+b.P,M=a.M+b.M;
         if(P+M<=D0)next.push({E:a.E+b.E,P,M});
       }agg=next;
     }
     let cand=[];
     for(const e of opts[i])for(const a of agg)if(q*f.b[i]+a.E-e>=0n){
       const P=max(e,a.P),M=max(-e,a.M);
       if(P+M<=D0)cand.push({E:e,P,M});
     }
     const grouped=new Map();
     for(const a of cand){
       const key=String(a.E);let g=grouped.get(key)||[];
       if(g.some(b=>b.P<=a.P&&b.M<=a.M))continue;
       g=g.filter(b=>!(a.P<=b.P&&a.M<=b.M));g.push(a);grouped.set(key,g);
     }
     states[i]=[...grouped.values()].flat();c.dpStates+=states[i].length;
     ck(states[i].length>0,"floor feasible");
   }
   return states[0].map(a=>a.P+a.M).reduce(min);
 }
 function checkOpt(f,n,q,bruteForce){
   let {D0,opts}=boundedLifts(f,n,q),D=dp(f,n,q,D0,opts),cut=candidateCuts(f,n,q);
   if(bruteForce)ck(D===brute(f,n,q,D0,opts),"global optimum");
   ck(D<=cut,"DP vs cuts");
   if(D<n){ck(cut===D,"short-cut exactness");c.smallWidth++}else{ck(cut>=n,"large-width certificate");c.largeWidth++}
   c.exactOptima++;return D;
 }
 function nearest(x,n){return (2n*x+n)/(2n*n)}
 function approx(z,m,Q,anchor){
   const cap=pow(Q,anchor?z.length-1:z.length);
   for(let q=1n;q<=min(cap,m);q++){
     let j=z.map(x=>nearest(q*x,m));
     if(z.every((x,i)=>abs(q*x-m*j[i])*Q<m)){
       c.approximationChecks++;return {q,j};
     }
   }
   throw Error("Dirichlet");
 }
 function basis(f,n,z,mode){
   const paths=[];
   for(const path of f.paths){
     let S=0n,C=0n,R=0n,records=[{S:0n,coeff:z.map(()=>0n),r:0n}];
     for(const v of path){
       S+=f.b[v];let coeff=z.map(()=>0n),r=S;
       if(mode===0){
         for(let k=0;k<z.length;k++){coeff[k]=r/z[k];r-=coeff[k]*z[k]}
       }else{
         for(let k=1;k<z.length;k++){coeff[k]=BigInt(rand(7)-3);r-=coeff[k]*z[k]}
         coeff[0]=r/z[0];r-=coeff[0]*z[0];
       }
       ck(sum(coeff.map((a,i)=>a*z[i]))+r===S,"basis representation");
       if(coeff.some(x=>x<0n))c.signedCoefficients++;
       C=max(C,sum(coeff.map(abs)));R=max(R,abs(r));records.push({S,coeff,r});
     }
     paths.push({path,records,C,R,H:S});
   }
   return {paths,C:sum(paths.map(x=>x.C)),R:sum(paths.map(x=>x.R))};
 }
 function arcRound(f,n,q,paths){
   let j=Array(f.N).fill(0n),W=0n;
   for(const {path,records} of paths){
     let r=records.map(a=>mod(q*a.S,n)),s=[...new Set(r)].sort((a,b)=>a<b?-1:a>b?1:0),gap=-1n,cut=0n;
     for(let i=0;i<s.length;i++){
       const next=i+1<s.length?s[i+1]:s[0]+n;
       if(next-s[i]>gap){gap=next-s[i];cut=mod(next,n)}
     }
     const lift=x=>x<cut?x+n:x,base=lift(0n),L=records.map((a,i)=>(q*a.S-lift(r[i])+base)/n);
     for(let k=0;k<path.length;k++){j[path[k]]=L[k+1]-L[k];ck(j[path[k]]>=0n,"nonnegative path increments")}
     W+=n-gap;c.basisPathChecks++;
   }
   const D=idealRange(f,n,q,j);ck(D<=W,"ideal width vs path width");
   return {D,j};
 }
 function checkBasis(f,n,z,Q,mode,actual){
   let b=basis(f,n,z,mode),{q,j}=approx(z,n,Q,false),a=arcRound(f,n,q,b.paths);
   ck(Q*a.D<=2n*n*b.C+2n*Q*q*b.R,"direct basis bound");
   if(actual){
     let W=sum(f.t),B=f.beta===2n?4n*q:0n;
     ck(f.p[0]<=pow(f.beta,a.D+B)*pow(7n-f.beta,q*W)*pow(f.I[0],q),"actual uniform oscillation");
     c.localNormChecks++;
   }
   let m=z[0];ck(m>=1n&&m<=n,"anchor range");
   let v=approx(z,m,Q,true),qq=nearest(n*v.q,m),w=arcRound(f,n,qq,b.paths);
   ck(qq>=1n&&2n*abs(qq*m-n*v.q)<=m,"nearest");
   ck(2n*m*Q*w.D<=m*Q*f.H[0]+4n*n*v.q*Q*b.R+4n*n*m*b.C,"anchored width");
   c.anchorChecks++;
 }
 for(let it=0;it<600;it++){
   const N=1+rand(7),pa=[-1],b=[],t=[],beta=rand(2)?2:5;
   for(let i=0;i<N;i++){if(i)pa.push(rand(i));b.push(beta===2?1+rand(7):rand(8));t.push(beta===5?1+rand(3):rand(3));if(beta===2&&b[i]===1&&t[i]===0)b[i]=2;if(beta===5&&b[i]===0&&t[i]===1)t[i]=2}
   let f=shape(pa,b,t,beta),n=1n+f.H[0]+BigInt(rand(12)),q=1n+BigInt(rand(8));
   checkOpt(f,n,q,N<=6);
   let z=Array.from({length:1+rand(3)},()=>1n+BigInt(rand(Number(n))));
   checkBasis(f,n,z,2n+BigInt(rand(6)),it%2,false);c.trees++;
 }
 function fac(x){let a=[];for(let p=2n;p*p<=x;p+=(p===2n?1n:2n))while(x%p===0n){a.push(p);x/=p}if(x>1n)a.push(x);return a}
 for(const beta of [2,5])for(let n=1;n<=(beta===2?22:11);n++){
   let z=pow(beta,n)+1n;while(z%BigInt(7-beta)===0n)z/=BigInt(7-beta);
   for(const p of new Set(fac(z))){
     if(p===2n||p===5n)continue;let pa=[],b=[],t=[],seen=new Set(),ok=true;
     function add(v,par){if(seen.has(String(v))||v===2n||v===5n){ok=false;return}seen.add(String(v));let x=v+1n,h=0,w=0;while(x%BigInt(beta)===0n){x/=BigInt(beta);h++}while(x%BigInt(7-beta)===0n){x/=BigInt(7-beta);w++}let i=pa.length;pa.push(par);b.push(h);t.push(w);for(let child of fac(x))add(child,i)}
     add(p,-1);if(!ok||pa.length>20)continue;
     let f=shape(pa,b,t,beta);if(prod(f.p.map(x=>x+1n))>=2n*prod(f.p))continue;
     ck(f.p[0]===p,"actual prime tree");c.localPrimeTrees++;
     for(let q=1;q<=4;q++){
       let D=checkOpt(f,BigInt(n),BigInt(q),pa.length<=5);
       ck(p<=pow(beta,D+(beta===2?4n*BigInt(q):0n))*pow(7-beta,BigInt(q)*sum(f.t))*pow(f.I[0],q),"actual optimum norm");
       c.localNormChecks++;
     }
     checkBasis(f,BigInt(n),[BigInt(n),max(1n,f.H[0]/2n)],3n,0,true);
   }
 }
 // Dense relaxed profiles: prefix charges omit at most three residues of [0,n).
 for(let n=10;n<=240;n++){
   let nn=BigInt(n),S=Array.from({length:n-4},(_,i)=>BigInt(i)).concat([nn-2n]);
   for(let q=1;q<=n;q++){
     let qq=BigInt(q),r=[...new Set(S.map(x=>mod(qq*x,nn)))].sort((a,b)=>a<b?-1:a>b?1:0),g=0n;
     for(let i=0;i<r.length;i++){let next=i+1<r.length?r[i+1]:r[0]+nn;g=max(g,next-r[i])}
     ck(nn-g>=nn-4n*qq,"dense phase obstruction");c.denseControls++;
   }
 }
 // Division-free aggregate rearrangements with actual admissible parameters.
 for(let i=0;i<10000;i++){
   let n=1n+BigInt(rand(10000)),m=1n+BigInt(rand(Number(n))),t=1n+BigInt(rand(8)),C=BigInt(rand(100)),R=BigInt(rand(200)),B=1n+BigInt(rand(500)),Q=16n*t*max(1n,C),M=1n+BigInt(rand(200));
   // n/(2t) <= 4 n M(B+R)/m + 4n C/Q.
   if(m*Q<=8n*t*M*(B+R)*Q+8n*t*C*m){ck(m<=16n*t*M*(B+R),"aggregate anchor bound");c.aggregateChecks++}
 }
 return {status:"PASS",counts:c,scope:"Finite exact controls of optimal rounding, signed coefficient bases, local norms, and dense relaxed height profiles. Synthetic profiles and local trees are not full H2 solutions."};
}
console.log(JSON.stringify(audit(),null,2));
