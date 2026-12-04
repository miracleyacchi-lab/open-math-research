function audit(){
  let state=20261204105277n;
  function rnd(n){state=(1664525n*state+1013904223n)%4294967296n;return Number((state>>7n)%BigInt(n))}
  const pow=(b,n)=>BigInt(b)**BigInt(n),abs=x=>x<0n?-x:x,sum=a=>a.reduce((x,y)=>x+y,0n);
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
  const counts={syntheticTrees:0,scales:0,negativeOffsets:0,polyEvaluations:0,normBounds:0,mod2Constants:0,balancedResultants:0,cyclotomicResultants:0,oddDeterminants:0,actualSourceClosures:0,actualTrees:0,actualScaleBounds:0,actualGcdBounds:0,primitivePackets:0,primeOrderChecks:0,exactNumericalConstants:0,divisorFactorIdentities:0};
  function ck(ok,msg){if(!ok)throw Error(msg)}
  function fac(n){let a=[];for(let q=2n;q*q<=n;q+=(q===2n?1n:2n))while(n%q===0n){a.push(q);n/=q}if(n>1n)a.push(n);return a}
  function mpow(a,b,m){let x=1n;while(b){if(b&1n)x=x*a%m;a=a*a%m;b>>=1n}return x}
  function order(p){let d=p-1n;for(const q of new Set(fac(d)))while(d%q===0n&&mpow(5n,d/q,p)===1n)d/=q;return d}
  function mul(a,b){let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c}
  function ev(a,x){return a.reduceRight((s,c)=>s*x+c,0n)}
  function divpoly(a,b){a=a.slice();let q=Array(a.length-b.length+1).fill(0n);for(let j=q.length-1;j>=0;j--){ck(a[j+b.length-1]%b[b.length-1]===0n,"polydiv");q[j]=a[j+b.length-1]/b[b.length-1];for(let i=0;i<b.length;i++)a[i+j]-=q[j]*b[i]}ck(a.every(x=>x===0n),"division remainder");return q}
  let phis=new Map();
  function phi(n){if(phis.has(n))return phis.get(n);let a=Array(n+1).fill(0n);a[0]=-1n;a[n]=1n;for(let d=1;d<n;d++)if(n%d===0)a=divpoly(a,phi(d));phis.set(n,a);return a}
  function det(A){A=A.map(a=>a.slice());let s=1n,prev=1n;const n=A.length;if(n===0)return 1n;
    for(let k=0;k<n-1;k++){let j=k;while(j<n&&A[j][k]===0n)j++;if(j===n)return 0n;if(j!==k){[A[k],A[j]]=[A[j],A[k]];s=-s}
      const p=A[k][k];for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){let t=A[i][j]*p-A[i][k]*A[k][j];ck(t%prev===0n,"Bareiss");A[i][j]=t/prev}
      for(let i=k+1;i<n;i++)A[i][k]=0n;prev=p}
    return s*A[n-1][n-1]}
  function res(a,b){const m=a.length-1,n=b.length-1;if(m===0)return pow(a[0],n);
    const A=Array.from({length:m+n},()=>Array(m+n).fill(0n));
    for(let i=0;i<n;i++)for(let j=0;j<=m;j++)A[i][i+j]=a[m-j];
    for(let i=0;i<m;i++)for(let j=0;j<=n;j++)A[n+i][i+j]=b[n-j];
    return det(A)}
  function forest(parent,h,w){
    let N=parent.length,ch=Array.from({length:N},()=>[]),p=[];
    for(let i=1;i<N;i++)ch[parent[i]].push(i);
    for(let i=N-1;i>=0;i--)p[i]=pow(2,h[i])*pow(5,w[i])*ch[i].reduce((x,j)=>x*p[j],1n)-1n;
    return {N,ch,p,h,w,H:sum(h.map(BigInt)),W:sum(w.map(BigInt))}
  }
  function encode(f,u){
    const {N,ch,p,h,w,H,W}=f,j=w.map(x=>Math.floor((2*x+u)/(2*u))),delta=w.map((x,i)=>x-j[i]*u),R=sum(delta.map(x=>BigInt(Math.abs(x)))),J=sum(j.map(BigInt));
    const P=[],E=[],active=[];let L=0;
    for(let i=N-1;i>=0;i--){
      active[i]=j[i]>0||ch[i].some(x=>active[x]);
      if(active[i]&&!ch[i].some(x=>active[x]))L++;
      E[i]=BigInt(Math.max(0,-delta[i]))+sum(ch[i].map(x=>E[x]));
      let a=[pow(2,h[i])*pow(5,Math.max(0,delta[i]))];
      for(const c of ch[i])a=mul(a,P[c]);a=Array(j[i]).fill(0n).concat(a);a[0]-=pow(5,E[i]);P[i]=a;
      ck(ev(a,pow(5,u))===pow(5,E[i])*p[i],"polynomial evaluation");counts.polyEvaluations++;
      ck(a[0]%2n!==0n&&a.slice(1).every(x=>x%2n===0n),"parity");counts.mod2Constants++;
    }
    const a=P[0],norm=sum(a.map(abs));
    ck(BigInt(a.length-1)===J&&L<=N&&BigInt(L)<=H,"degree/width");
    ck(norm<=pow(2,H+BigInt(L))*pow(5,R),"active norm");counts.normBounds++;
    ck(BigInt(u)*J===W-sum(delta.map(BigInt)),"degree identity");
    counts.scales++;counts.negativeOffsets+=delta.filter(x=>x<0).length;
    return {a,norm,J,R,L:BigInt(L)}
  }
  function checkRes(f,u,d,actual){
    const {a,norm,J,R,L}=encode(f,u),{H,W,p}=f;
    d=BigInt(d);let U=BigInt(u),z=(2n*d+U)/(2n*U),r=d-z*U;
    ck(z>=1n&&2n*abs(r)<=U,"balanced");
    if(z+J<=30n){
      let b=Array(Number(z)+1).fill(0n);b[0]=pow(5,r<0n?-r:0n);b[Number(z)]=pow(5,r>0n?r:0n);
      const r0=abs(res(a,b));ck(r0%2n===1n,"nonzero odd binomial resultant");counts.oddDeterminants++;
      ck(r0<=pow(norm,z)*pow(5,J*abs(r)),"binomial radius bound");counts.balancedResultants++;
      if(actual)ck(r0%p[0]===0n,"actual binomial divisibility");
    }
    let rho=2n*d/gcd(2n*d,U);
    if(rho<=24n){
      const b=phi(Number(rho)),t=BigInt(b.length-1);
      if(t+J<=30n){let r0=abs(res(a,b));ck(r0%2n===1n,"nonzero odd cyclotomic resultant");counts.oddDeterminants++;
        ck(r0<=pow(norm,t),"cyclotomic unit-circle bound");counts.cyclotomicResultants++;
        if(actual)ck(r0%p[0]===0n&&mpow(5n,U*rho,p[0])===1n,"actual cyclotomic divisibility");
      }
    }
    if(actual){
      function bound(x,y){if(x>=0n)ck(pow(5,x)<pow(2,y),"integer log comparison")}
      bound(U*W-2n*(d+U)*R,(2n*d-U)*H+(2n*d+U)*L+2n*U);
      bound(U*W-4n*d*R,6n*d*H);counts.actualScaleBounds++;
      if(R===0n){bound(U*W,6n*d*H);counts.actualGcdBounds++}
      if(rho<=100n){let t=BigInt(phi(Number(rho)).length-1);bound(W-t*R,(t-1n)*H+t*L+1n)}
    }
  }
  for(let it=0;it<420;it++){
    let N=1+rnd(8),parent=[-1],h=[],w=[];
    for(let i=0;i<N;i++){if(i)parent.push(rnd(i));h.push(1+rnd(4));w.push(rnd(9));if(h[i]===1&&w[i]===0)h[i]=2}
    if(!w.some(x=>x>0))w[0]=1;
    let f=forest(parent,h,w);counts.syntheticTrees++;
    for(let k=0;k<3;k++){let u=1+rnd(15),d=u+rnd(20);checkRes(f,u,d,false)}
  }
  for(let e=1;e<=13;e++){
    let q=(pow(5,e)+1n)/2n,seen=new Set(),trees=[],ok=true;
    function add(v,parent,pa,h,w){if(v===2n||v===5n||seen.has(v.toString())){ok=false;return}
      seen.add(v.toString());let i=pa.length;pa.push(parent);let x=v+1n,hh=0,ww=0;
      while(x%2n===0n){x/=2n;hh++}while(x%5n===0n){x/=5n;ww++}h.push(hh);w.push(ww);
      for(const p of fac(x))add(p,i,pa,h,w)}
    for(const p of fac(q)){let pa=[],h=[],w=[];add(p,-1,pa,h,w);trees.push(forest(pa,h,w))}
    if(!ok)continue;let Fnum=1n,Fden=1n,W=0n,H=0n;
    for(const f of trees){W+=f.W;H+=f.H;for(const p of f.p){Fnum*=p+1n;Fden*=p}}
    if(Fnum>=2n*Fden||W>=BigInt(e)||pow(2,H)>=pow(5,BigInt(e)-W))continue;
    counts.actualSourceClosures++;
    let packets=new Map();
    for(const f of trees){
      let o=order(f.p[0]);ck(o%2n===0n&&BigInt(e)%(o/2n)===0n&&BigInt(e)/(o/2n)%2n===1n,"primitive order");counts.primeOrderChecks++;
      const d=Number(o/2n);packets.set(d,(packets.get(d)||1n)*f.p[0]);counts.actualTrees++;
      ck(f.W<BigInt(d),"tree return < order index");
      for(let u=1;u<=d;u++)checkRes(f,u,d,true);
    }
    for(let d=1;d<=e;d++)if(e%d===0&&(e/d)%2===1){
      let Q=ev(phi(2*d),5n);if(Q%2n===0n)Q/=2n;
      ck(Q===(packets.get(d)||1n),"exact primitive packet");counts.primitivePackets++;
    }
  }
  for(const [a,b] of [[7,3],[16,7]]){ck(pow(2,a)<pow(5,b) ? a===16 : a===7,"log constant");counts.exactNumericalConstants++}
  ck(16n<(9n-2n)**2n,"sqrt3 bound");counts.exactNumericalConstants++;
  for(let j=1;j<=100;j++){
    let a=Array(j+4).fill(0n),b=Array(j+4).fill(0n);
    a[3]+=1n;a[2]-=1n;
    for(let i=1;i<=j;i++){a[i+3]+=1n;a[i+2]-=1n;a[i+1]-=1n;a[i]+=1n}
    b[j+3]+=1n;b[j+2]-=1n;b[j+2]+=1n;b[j+1]-=1n;b[2]-=1n;b[1]+=1n;
    ck(a.every((x,i)=>x===b[i]),"geometric divisor identity");counts.divisorFactorIdentities++;
  }
  return {status:"PASS",counts,scope:"Exact integer regression checks. Synthetic labels need not be prime or distinct. Actual local five-source closures are not full H2 solutions. Determinants use Bareiss; universal proofs are separate."}
}
console.log(JSON.stringify(audit(),null,2));
