function audit(){
 const c={profiles:0,repeatedLevels:0,distinctApproximations:0,weightedOffsetChecks:0,negativeOffsets:0,polyEvals:0,polyNorms:0,degrees:0,balancedRemainders:0,largeThresholds:0,localAlternatives:0,aggregateImplications:0,actualSourceClosures:0,actualChargedTrees:0,resultantChecks:0,nonzeroResultants:0,linearLargeScaleChecks:0};
 let state=105220261204n;
 const rnd=n=>{state=(1664525n*state+1013904223n)%4294967296n;return Number((state>>8n)%BigInt(n))};
 const abs=x=>x<0n?-x:x,sum=a=>a.reduce((x,y)=>x+y,0n),pow=(b,k)=>BigInt(b)**BigInt(k),ck=(x,s)=>{if(!x)throw Error(s)};
 const ceil=(a,b)=>(a+b-1n)/b;
 function mul(a,b){const out=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)out[i+j]+=a[i]*b[j];return out}
 const ev=(p,x)=>p.reduceRight((s,a)=>s*x+a,0n);
 function approx(values,n){
  const k=BigInt(values.length),W=sum(values),m=values.reduce((x,y)=>x>y?x:y,0n),Q=ceil(64n*k*n,W),types=[...new Set(values.map(x=>x.toString()))].map(BigInt),l=types.length;
  for(let q=1n;q<=m&&q<=pow(Q,l-1);q++){
    const js=values.map(x=>(2n*q*x+m)/(2n*m));
    if(values.every((x,i)=>abs(q*x-m*js[i])*Q<m)){
      ck(q<=pow(Q,l-1),"dimension");ck(values.every((x,i)=>js[i]>=0n&&js[i]<=q&&(x!==m||js[i]===q)),"anchor");
      const D=sum(js);ck(D*m*Q<=q*W*Q+k*m,"weighted degree");ck(D*m<=2n*q*W,"degree upper");
      c.distinctApproximations++;if(l<values.length)c.repeatedLevels++;
      return {k,W,m,Q,q,js,D,l};
    }
  }
  throw Error("approximation failure");
 }
 function determinant(A){A=A.map(r=>r.slice());const n=A.length;let s=1n,d=1n;if(!n)return 1n;for(let i=0;i<n-1;i++){let j=i;while(j<n&&A[j][i]===0n)j++;if(j===n)return 0n;if(j!==i){[A[i],A[j]]=[A[j],A[i]];s=-s}const p=A[i][i];for(let j=i+1;j<n;j++)for(let k=i+1;k<n;k++){const a=p*A[j][k]-A[j][i]*A[i][k];ck(a%d===0n,"Bareiss");A[j][k]=a/d}for(let j=i+1;j<n;j++)A[j][i]=0n;d=p}return s*A[n-1][n-1]}
 function resultant(a,b){const m=a.length-1,n=b.length-1;if(m===1)return sum(b.map((x,i)=>x*pow(-a[0],i)*pow(a[1],n-i)));const A=Array.from({length:m+n},()=>Array(m+n).fill(0n));for(let i=0;i<n;i++)for(let j=0;j<=m;j++)A[i][i+j]=a[m-j];for(let i=0;i<m;i++)for(let j=0;j<=n;j++)A[n+i][i+j]=b[n-j];return determinant(A)}
 function tree(beta,n,p,h,w,actual=false){
  const N=p.length,children=Array.from({length:N},()=>[]),label=[];
  beta=BigInt(beta);n=BigInt(n);const gamma=7n-beta,kap=beta===2n?3n:1n;
  for(let i=1;i<N;i++)children[p[i]].push(i);
  for(let i=N-1;i>=0;i--)label[i]=pow(beta,h[i])*pow(gamma,w[i])*children[i].reduce((a,j)=>a*label[j],1n)-1n;
  const inds=Array.from({length:N},(_,i)=>i).filter(i=>h[i]>0);if(!inds.length)return;
  const vals=inds.map(i=>BigInt(h[i])),a=approx(vals,n),{k,W,m,Q,q,js,D}=a;
  ck(W<=n,"source own total");const u=m/q;ck(u>=1n,"scale");
  const j=Array(N).fill(0n);inds.forEach((v,i)=>j[v]=js[i]);const d=h.map((x,i)=>BigInt(x)-j[i]*u);
  const B=BigInt(N)+kap*sum(w.map(BigInt)),L=B+sum(d.map(abs));
  ck(q*Q*sum(d.map(abs))<=k*m+q*Q*D,"offset sum");c.weightedOffsetChecks++;c.negativeOffsets+=d.filter(x=>x<0n).length;
  const P=[],E=[],Ls=[];
  for(let i=N-1;i>=0;i--){
    E[i]=(d[i]<0n?-d[i]:0n)+sum(children[i].map(x=>E[x]));
    Ls[i]=1n+abs(d[i])+kap*BigInt(w[i])+sum(children[i].map(x=>Ls[x]));
    let f=[pow(beta,d[i]<0n?0n:d[i])*pow(gamma,w[i])];for(const x of children[i])f=mul(f,P[x]);
    f=Array(Number(j[i])).fill(0n).concat(f);f[0]-=pow(beta,E[i]);P[i]=f;
    ck(ev(f,pow(beta,u))===pow(beta,E[i])*label[i],"polynomial value");c.polyEvals++;
    ck(sum(f.map(abs))<=pow(beta,Ls[i]),"norm");c.polyNorms++;
  }
  ck(BigInt(P[0].length-1)===D&&Ls[0]===L,"degree and norm exponent");c.degrees++;
  const z=(2n*n+u)/(2n*u),r=n-z*u;
  ck(2n*abs(r)<=u&&z>=1n,"balanced remainder");c.balancedRemainders++;
  if(actual){
   ck((pow(beta,n)+1n)%label[0]===0n,"actual divisor");
   // These local closures have F<2, checked exactly.
   const num=label.reduce((s,x)=>s*(x+1n),1n),den=label.reduce((s,x)=>s*x,1n);
   if(num>=2n*den)return;
   c.actualChargedTrees++;
   if(D+z<=70n){const T=Array(Number(z)+1).fill(0n);T[0]=pow(beta,r<0n?-r:0n);T[Number(z)]=pow(beta,r>0n?r:0n);const res=resultant(P[0],T);ck(res%label[0]===0n,"res divisibility");c.resultantChecks++;if(res!==0n)c.nonzeroResultants++}
   ck(m*m*W<128n*n*q*(m*B+2n*q*W),"local theorem on real divisor");c.localAlternatives++;
  }
 }
 for(let a=0;a<600;a++){
  const N=1+rnd(10),beta=rnd(2)?2:5,types=Array.from({length:1+rnd(4)},()=>1+rnd(22)),p=[-1],h=[],w=[];
  for(let i=0;i<N;i++){if(i)p.push(rnd(i));h.push(rnd(4)?types[rnd(types.length)]:0);w.push(beta===5?1+rnd(4):rnd(5));if(h[i]+w[i]===0)h[i]=2;if(beta===2&&h[i]===0)h[i]=1}
  if(!h.some(x=>x>0))h[0]=2;
  const n=h.reduce((a,b)=>a+b,0)+rnd(20);
  tree(beta,n,p,h,w);c.profiles++;
 }
 // Large exact arithmetic controls for the hypothetical forbidden threshold.
 for(let it=0;it<5000;it++){
  const k=BigInt(1+rnd(30)),q=BigInt(1+rnd(100)),B=k+BigInt(rnd(1000)),t=BigInt(1+rnd(20)),s=BigInt(1+rnd(Number(k)));
  const m=256n*t*q*(B+2n*q*k)+BigInt(rnd(20000)),W=m*s,n=t*W,Q=ceil(64n*k*n,W);
  ck(m*m*W>=128n*n*q*(m*B+2n*q*W),"chosen threshold");
  const D=q*s+k/Q,u=m/q,L=B+D+k*m/(q*Q),j=(2n*n+u)/(2n*u),r=n-j*u;
  ck(u>=L+3n,"Cauchy gap");ck(128n*j*L<=9n*W,"first term");ck(64n*D<=W,"degree small");ck(64n*D*u<=65n*W,"degree scale");
  ck(32n*(j*L+D*(abs(r)+1n))<=19n*W,"resultant mass");ck(19n*W<32n*(W-1n),"mass contradiction");c.largeThresholds++;
 }
 // Exact local-alternative-to-aggregate implications for arbitrary positive costs.
 for(let it=0;it<20000;it++){
  const n=BigInt(1+rnd(1000000)),H=BigInt(1+rnd(200)),k=BigInt(1+rnd(Number(H))),B=H+BigInt(rnd(Number(H)+1)),M=BigInt(1+rnd(10000)),q=1n+BigInt(rnd(Number(M)));
  const a=256n*n*k*q*B,b=512n*n*k*k*q*q,target=529n*n*M*M*H*H;
  ck(a<target&&b<target,"aggregation");c.aggregateImplications++;
 }
 function fac(x){const a=[];for(let p=2n;p*p<=x;p+=(p===2n?1n:2n))while(x%p===0n){a.push(p);x/=p}if(x>1n)a.push(x);return a}
 for(const beta of [2,5])for(let n=1;n<=(beta===2?22:11);n++){
  let z=pow(beta,n)+1n;const gamma=7-beta;while(z%BigInt(gamma)===0n)z/=BigInt(gamma);
  const seen=new Set(),trees=[];let ok=true,W=0;
  for(const r of fac(z)){
   const p=[],h=[],w=[];function add(x,par){if(seen.has(x.toString())||x===2n||x===5n){ok=false;return}seen.add(x.toString());const i=p.length;p.push(par);let y=x+1n,a=0,b=0;while(y%BigInt(beta)===0n){y/=BigInt(beta);a++}while(y%BigInt(gamma)===0n){y/=BigInt(gamma);b++}h.push(a);w.push(b);W+=a;for(const child of fac(y))add(child,i)}
   add(r,-1);trees.push({p,h,w});
  }
  if(!ok||W>n)continue;c.actualSourceClosures++;
  for(const t of trees)tree(beta,n,t.p,t.h,t.w,true);
 }
 // Direct prime divisor, negative balanced remainder, no common global scale:
 const p=31249n,b=5n,n=868n,u=6n,j=(2n*n+u)/(2n*u),r=n-j*u;
 ck(fac(p).length===1&&p===2n*pow(b,u)-1n&&(pow(b,n)+1n)%p===0n&&r===-2n,"linear divisor witness");
 const T=Array(Number(j)+1).fill(0n);T[0]=pow(b,-r);T[Number(j)]=1n;const res=resultant([-1n,2n],T);ck(res===1n+25n*pow(2,j)&&res%p===0n,"balanced linear resultant");c.linearLargeScaleChecks++;
 return {status:"PASS",counts:c,scope:"Exact finite regression tests. Synthetic trees may have composite or repeated labels. Small local source closures are not full H2 solutions. Threshold cases are abstract integer implications."}
}
console.log(JSON.stringify(audit(),null,2));
