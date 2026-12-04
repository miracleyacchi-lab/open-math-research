function audit(){
 const out={status:"PASS",counts:{syntheticForests:0,localApproximations:0,negativeOffsets:0,polynomialEvaluations:0,polynomialNorms:0,degreeChecks:0,exactApproximationChecks:0,independentScaleForests:0,budgetProfiles:0,integerGapChecks:0,actualSourceForests:0,sourceDivisibility:0,nonconstantResultants:0,nonzeroResultants:0,largeScaleResultants:0,linearSourceWitnesses:0},notes:"Synthetic labels may be composite or repeated. Small exact local source closures are not full H2 solutions. All comparisons use integer arithmetic. Finite controls do not prove the universal theorem."};
 let state=202612041052n; const rnd=n=>{state=(1664525n*state+1013904223n)%4294967296n;return Number(state%BigInt(n))};
 const pow=(b,n)=>BigInt(b)**BigInt(n),abs=x=>x<0n?-x:x,sum=a=>a.reduce((x,y)=>x+y,0n),ck=(x,m)=>{if(!x)throw Error(m)};
 const polyMul=(a,b)=>{const c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c};
 const ev=(a,x)=>a.reduceRight((s,v)=>s*x+v,0n);
 const norm=a=>sum(a.map(abs));
 function approx(h,n,Q){
   const k=h.length,M=pow(Q,k);
   if(!k)return {q:1n,j:[]};
   for(let q=1n;q<=M&&q<=n;q++){
     const j=h.map(z=>(2n*q*z+n)/(2n*n));
     if(h.every((z,i)=>abs(q*z-n*j[i])*BigInt(Q)<n))return {q,j};
   }
   throw Error("Dirichlet failure");
 }
 function det(A){
   A=A.map(r=>r.slice());const n=A.length;let sign=1n,prev=1n;
   if(n===0)return 1n;
   for(let k=0;k<n-1;k++){
    let r=k;while(r<n&&A[r][k]===0n)r++;if(r===n)return 0n;
    if(r!==k){[A[k],A[r]]=[A[r],A[k]];sign=-sign}
    let p=A[k][k];
    for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){const v=A[i][j]*p-A[i][k]*A[k][j];ck(v%prev===0n,"Bareiss division");A[i][j]=v/prev}
    for(let i=k+1;i<n;i++)A[i][k]=0n;
    prev=p;
   }
   return sign*A[n-1][n-1]
 }
 function resultant(a,b){
   const m=a.length-1,n=b.length-1;
   if(m===1){const c=a[1],d=a[0];return sum(b.map((v,i)=>v*pow(-d,i)*pow(c,n-i)))}
   const s=m+n,A=Array.from({length:s},()=>Array(s).fill(0n));
   for(let i=0;i<n;i++)for(let j=0;j<=m;j++)A[i][i+j]=a[m-j];
   for(let i=0;i<m;i++)for(let j=0;j<=n;j++)A[n+i][i+j]=b[n-j];
   return det(A)
 }
 function process(beta,n,parent,h,w,marked,actual=false){
   beta=BigInt(beta);n=BigInt(n);const gamma=7n-beta,kap=beta===2n?3n:1n;
   const N=parent.length,children=Array.from({length:N},()=>[]),roots=[],labels=[],tree=[];
   for(let i=0;i<N;i++){if(parent[i]<0){roots.push(i);tree[i]=i}else{children[parent[i]].push(i);tree[i]=tree[parent[i]]}}
   for(let i=N-1;i>=0;i--)labels[i]=pow(beta,h[i])*pow(gamma,w[i])*children[i].reduce((a,j)=>a*labels[j],1n)-1n;
   const K=marked.filter(Boolean).length,Q=4*Math.max(1,K);
   ck(sum(h.map(BigInt))<=n,"source own budget");
   let distinct=new Set(),totalB=0n,totalD=0n,totalL=0n;
   for(const root of roots){
     const inds=Array.from({length:N},(_,i)=>i).filter(i=>tree[i]===root),marks=inds.filter(i=>marked[i]),weights=marks.map(i=>BigInt(h[i]));
     const {q,j}=approx(weights,n,Q),s=n/q,r=n%q,D=sum(j),mi=sum(weights);
     out.counts.localApproximations++;distinct.add(q.toString());
     ck(q>=1n&&q<=pow(Q,marks.length),"q bound");ck(D*n*BigInt(Q)<=q*mi*BigInt(Q)+BigInt(marks.length)*n,"local degree bound");
     let J=Array(N).fill(0n);marks.forEach((v,i)=>J[v]=j[i]);
     const delta=Array(N).fill(0n);let B=0n;
     for(const i of inds){delta[i]=BigInt(h[i])-J[i]*s;B+=1n+kap*BigInt(w[i])+(marked[i]?0n:BigInt(h[i]));if(marked[i]){
       ck(abs(q*BigInt(h[i])-n*J[i])*BigInt(Q)<n,"approx strict");
       ck(abs(delta[i])*q*BigInt(Q)<=n+q*BigInt(Q)*J[i],"signed delta");
       out.counts.exactApproximationChecks++;
       if(delta[i]<0n)out.counts.negativeOffsets++;
     }}
     const P=[],E=[],L=[];
     for(const i of inds.slice().reverse()){
       E[i]=(delta[i]<0n?-delta[i]:0n)+sum(children[i].map(c=>E[c]));
       L[i]=1n+abs(delta[i])+kap*BigInt(w[i])+sum(children[i].map(c=>L[c]));
       let a=[pow(beta,delta[i]>0n?delta[i]:0n)*pow(gamma,w[i])];
       for(const c of children[i])a=polyMul(a,P[c]);
       a=Array(Number(J[i])).fill(0n).concat(a);a[0]-=pow(beta,E[i]);while(a.length>1&&a[a.length-1]===0n)a.pop();P[i]=a;
       ck(ev(a,pow(beta,s))===pow(beta,E[i])*labels[i],"polynomial eval");out.counts.polynomialEvaluations++;
       ck(norm(a)<=pow(beta,L[i]),"polynomial norm");out.counts.polynomialNorms++;
     }
     ck(BigInt(P[root].length-1)===D,"degree");out.counts.degreeChecks++;
     ck(q*L[root]*BigInt(Q)<=q*B*BigInt(Q)+BigInt(marks.length)*n+q*D*BigInt(Q),"weighted L");
     totalB+=q*B;totalD+=q*D;totalL+=q*L[root];
     if(actual){
       const p=labels[root];
       ck((pow(beta,n)+1n)%p===0n,"actual source division");out.counts.sourceDivisibility++;
       if(D>0n&&q<=30n){
        const T=Array(Number(q)+1).fill(0n);T[0]=1n;T[Number(q)]=pow(beta,r);
        const z=resultant(P[root],T);ck(z%p===0n,"resultant divisibility");out.counts.nonconstantResultants++;if(z!==0n)out.counts.nonzeroResultants++;
        if(s>=L[root]+3n){ck(z!==0n,"large scale nonzero");out.counts.largeScaleResultants++}
       }
     }
   }
   ck(totalL*BigInt(Q)<=totalB*BigInt(Q)+BigInt(K)*n+totalD*BigInt(Q),"global L bound");
   if(distinct.size>1)out.counts.independentScaleForests++;
 }
 for(let it=0;it<550;it++){
   const beta=rnd(2)?2:5,N=1+rnd(12),p=[],h=[],w=[],m=[];
   for(let i=0;i<N;i++){p[i]=(i===0||rnd(4)===0)?-1:rnd(i);h[i]=rnd(7);w[i]=1+rnd(4);if(beta===2&&h[i]===0)h[i]=1;if(beta===2)w[i]=rnd(4);if(h[i]+w[i]===1&&(beta===2&&h[i]===1||beta===5&&w[i]===1))w[i]++;m[i]=h[i]>0&&rnd(3)!==0}
   const n=Math.max(1,h.reduce((a,b)=>a+b,0)+rnd(12));process(beta,n,p,h,w,m);out.counts.syntheticForests++;
 }
 // Abstract large integer budgets: choose worst admissible local degrees and norm exponents.
 for(let it=0;it<2500;it++){
  const t=BigInt(1+rnd(5)),r=1+rnd(9),ks=Array.from({length:r},()=>rnd(5)),K=ks.reduce((a,b)=>a+b,0),k=Math.max(...ks),Q=4n*t*BigInt(Math.max(K,1)),M=pow(Q,k);
  const B=Array.from({length:r},()=>BigInt(1+rnd(10000))),BT=sum(B),threshold=16n*t*(M*BT>M*M?M*BT:M*M),n=threshold+BigInt(rnd(100000));
  const q=ks.map(x=>{const b=pow(Q,x);return 1n+BigInt(rnd(1000000))%b});
  let remain=n;const w=ks.map(x=>{if(!x)return 0n;const z=remain*BigInt(rnd(10))/10n;remain-=z;return z});
  const D=ks.map((x,i)=>(q[i]*w[i]*Q+BigInt(x)*n)/(n*Q));
  const L=ks.map((x,i)=>B[i]+BigInt(x)*n/(q[i]*Q)+D[i]);
  const qD=sum(q.map((x,i)=>x*D[i])),qL=sum(q.map((x,i)=>x*L[i]));
  ck(4n*qD<=5n*M*M,"sum qD");
  ck(64n*t*qL<=25n*n,"sum qL");
  ck(32n*t*(qL+qD)<=15n*n,"mass cap");
  for(let i=0;i<r;i++){ck(n/q[i]>=L[i]+3n,"Cauchy scale");out.counts.integerGapChecks++}
  out.counts.budgetProfiles++;
 }
 function fac(x){let a=[];for(let d=2n;d*d<=x;d+=(d===2n?1n:2n))while(x%d===0n){a.push(d);x/=d}if(x>1n)a.push(x);return a}
 for(const beta of [2,5])for(let n=1;n<=(beta===2?21:11);n++){
  const gamma=7-beta;let z=pow(beta,n)+1n;while(z%BigInt(gamma)===0n)z/=BigInt(gamma);
  let p=[],h=[],w=[],seen=new Set(),ok=true;
  function add(v,par){
   if(v===2n||v===5n||seen.has(v.toString())){ok=false;return}
   seen.add(v.toString());let i=p.length;p.push(par);let x=v+1n,a=0,b=0;while(x%BigInt(beta)===0n){x/=BigInt(beta);a++}while(x%BigInt(gamma)===0n){x/=BigInt(gamma);b++}h.push(a);w.push(b);for(const y of fac(x))add(y,i)
  }
  for(const v of fac(z))add(v,-1);
  if(!ok||!p.length||h.reduce((a,b)=>a+b,0)>n)continue;
  process(beta,n,p,h,w,h.map(x=>x>0),true);out.counts.actualSourceForests++;
 }
 // A nontrivial actual prime-divisor example with large scale and linear resultant:
 // 31249=2*5^6-1, ord_31249(5)=1736, so n=868, q=144,s=6,r=4.
 const p=31249n,n=868n,q=144n,s=n/q,r=n%q;
 ck(fac(p).length===1&&p===2n*pow(5,s)-1n&&(pow(5,n)+1n)%p===0n,"linear witness source");
 const res=pow(5,r)+pow(2,q);
 ck(res%p===0n&&res>0n&&s>=2n+3n,"large scale witness");out.counts.linearSourceWitnesses++;
 return out;
}
console.log(JSON.stringify(audit(),null,2));
