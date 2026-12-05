// Independent exact BigInt implementation; no floating-point logarithms.
const pow=(b,e)=>b**BigInt(e);
const abs=x=>x<0n?-x:x;
const check=x=>{if(!x)throw Error('assertion failed')};
function balanced(n){
  // Ordinary radix conversion followed by signed carry, rather than divmod on n+2.
  const a=[]; let v=n;
  while(v){a.push(Number(v%5n));v/=5n}
  for(let i=0;i<a.length;i++)if(a[i]>2){a[i]-=5; if(i+1===a.length)a.push(1);else a[i+1]++}
  return a.map((d,z)=>[z,d]).filter(x=>x[1]).reverse()
}
function v5(x){let z=0;while(x%5n===0n){x/=5n;z++}return z}
function source(n,m){
  const C=m?pow(2n,m)+1n:1n, Z=pow(2n,n)+1n;
  check(Z%C===0n);const Q=Z/C, A=balanced(Q), W=A[0][0], b=n.toString(2).length;
  check(Q>1n&&Q%2n===1n);check(A.reduce((s,[z,d])=>s+BigInt(d)*pow(5n,z),0n)===Q);
  check(W<=n&&v5(Q)===A.at(-1)[0]&&v5(Q)<=b+1);
  check(v5(Z)===(n%4===2?1+v5(BigInt(n/2)):0));
  let f=0,t=0,P=0n;
  for(let j=0;j<A.length;j++){
    const [z,d]=A[j];P+=BigInt(d)*pow(5n,z);
    check(2n*P>pow(5n,W)&&2n*P<pow(5n,W+1));
    check(P%pow(5n,z)===0n&&P/pow(5n,z)<pow(5n,W-z+1));
    if(m){const q=abs(pow(2n,n-m)-P),gap=j+1<A.length?Math.min(m,W-A[j+1][0]):m;
      check(q>0n&&q*pow(2n,gap)<10n*P);f++}
    const q=abs(pow(2n,n)-C*P);check(q>0n);
    if(j+1<A.length){const gap=W-A[j+1][0];
      check(abs(Q-P)*pow(5n,gap)<5n*P&&q*pow(5n,gap)<7n*C*P);t++}
  }
  return [A.length,f,t]
}
function forest(seed,N){
  const parent=[],children=Array.from({length:N},()=>[]),h=[],w=[];
  for(let i=0;i<N;i++){
    const p=(seed*13+i*5+i*i)%(i+1);parent.push(p===i?-1:p);
    if(p!==i)children[p].push(i);
    h.push(1+(seed*17+i*7)%6);w.push((seed*31+i*11)%15)
  }
  const labels=Array(N).fill(1n);
  for(let i=N-1;i>=0;i--)labels[i]=pow(2n,h[i])*pow(5n,w[i])*children[i].reduce((p,j)=>p*labels[j],1n)-1n;
  const c=seed%4, Q=pow(5n,c)*parent.reduce((p,v,i)=>v<0?p*labels[i]:p,1n);
  let I=0, sum=0n;
  for(let mask=0;mask<(1<<N);mask++){
    const selected=i=>Boolean(mask&(1<<i));
    if(parent.some((p,i)=>selected(i)&&p>=0&&!selected(p)))continue;
    let H=0,W=c,neg=0;I++;
    for(let i=0;i<N;i++)if(selected(i)){H+=h[i];W+=w[i]}
    else if(parent[i]<0||selected(parent[i]))neg++;
    sum+=(neg%2?-1n:1n)*pow(2n,H)*pow(5n,W);
  }
  check(sum===Q&&I<=2**N);
  const H=h.reduce((a,b)=>a+b,0);
  check(balanced(Q).reduce((a,[,d])=>a+Math.abs(d),0)<=4*(H+1)*I);
  return I;
}
let carry=0;for(let q=-2000;q<=2000;q++)for(let r=-2;r<=2;r++){check(Math.abs(q)+Math.abs(r)<=Math.abs(5*q+r));carry++}
check(28n**2n*30n**12n*3n**9n<25n*2n**82n);
check(14n*30n**5n*2n**5n<5n*2n**41n);
let source_cases=0,nonzero_digits=0,first_phase=0,second_phase=0;
function run(n,m){const [s,f,t]=source(n,m);source_cases++;nonzero_digits+=s;first_phase+=f;second_phase+=t}
for(let n=1;n<=500;n++)run(n,0);
for(let m=1;m<=60;m++)for(let r=3;r<=15;r+=2)run(m*r,m);
let forest_cases=0,forest_nodes=0,ideals=0;
for(let seed=1;seed<=200;seed++){const N=seed%13;ideals+=forest(seed,N);forest_cases++;forest_nodes+=N}
const caps=[];for(const K of [0,1,2,3,5,10,20,50,100]){
  const S=4n*BigInt(K+1)*pow(2n,K),L=2n*S;
  let j=0;while(pow(2n,j)-1n<L*BigInt(46+j))j++;
  check(j===0||pow(2n,j-1)-1n<L*BigInt(45+j));
  for(let i=j;i<j+32;i++)check(pow(2n,i)-1n>=L*BigInt(46+i));
  caps.push({K,S:S.toString(),j0:j,log2_cap:pow(2n,j).toString()});
}
console.log(JSON.stringify({carry,constant_checks:2,source_cases,nonzero_digits,first_phase,second_phase,forest_cases,forest_nodes,ideals,caps}));
