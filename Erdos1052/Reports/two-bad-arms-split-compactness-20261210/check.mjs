function verify(){
 const A=(b,m)=>{if(!b)throw Error(m)};
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
 const R=(a,b=1n)=>{const g=gcd(a,b);return[a/g,b/g]};
 const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
 const sum=a=>a.reduce(add,R(0n)),prod=a=>a.reduce(mul,R(1n));
 const fac=n=>{let m=new Map();for(let p=2n;p*p<=n;p++)while(n%p===0n){m.set(p,(m.get(p)||0)+1);n/=p}if(n>1n)m.set(n,1);return m};
 const cases=[[[2,1],[3,1]],[[2,2],[3,1],[5,1]],[[2,1],[3,2],[5,1]],[[2,6],[3,1],[5,1],[7,1],[13,1]],[[2,18],[3,1],[5,4],[7,1],[11,1],[13,1],[19,1],[37,1],[79,1],[109,1],[157,1],[313,1]]];
 let rows=0,paths=0,tails=0,weights=0,returns=0;
 for(const f of cases){
  const cs=f.map(([p,e])=>({p:BigInt(p),e,x:BigInt(p)**BigInt(e)})),fs=cs.map(c=>fac(c.x+1n));
  A(cs.reduce((z,c)=>z*(c.x+1n),1n)===2n*cs.reduce((z,c)=>z*c.x,1n),"UPN");
  for(const c of cs){A(fs.reduce((z,g)=>z+(g.get(c.p)||0),0)===c.e+(c.p===2n?1:0),"valuation");rows++}
  const S=cs.filter(c=>c.p!==2n&&fs.filter(g=>g.has(c.p)).length>=2),U=cs.filter(c=>c.p!==2n&&!S.includes(c));
  A(S.every(c=>c.e>=2),"split");
  const C=new Map(U.map(c=>[c,U.filter(y=>(c.x+1n)%y.x===0n)])),P=new Map(),next=new Map();
  for(const c of U){for(const y of C.get(c)){A(!P.has(y)&&c.x-1n>=2n*(y.x-1n),"forest");P.set(y,c)}if(C.get(c).length)next.set(C.get(c)[0],c)}
  const L=U.filter(c=>!C.get(c).length);
  for(const c of L)A([...fac(c.x+1n).keys()].every(p=>p===2n||S.some(y=>y.p===p)),"smooth leaf");
  A(U.length+S.length<=cs[0].e+1,"dyadic budget");
  let seen=new Set();
  for(const c of L){let v=c,arr=[];while(v){A(!seen.has(v),"disjoint");seen.add(v);arr.push(v);v=next.get(v)}
   A(le(prod(arr.map(y=>R(y.x+1n,y.x))),R(c.x+1n,c.x-1n)),"path product");
   A(le(sum(arr.map(y=>R(1n,y.x))),R(2n,c.x-1n)),"path sum");paths++}
  A(seen.size===U.length,"partition");
  for(const b of [2n,4n,8n,16n,32n,64n,128n,256n]){const m=b*b,high=sum(L.filter(c=>c.x>b).map(c=>R(1n,c.x-1n))),tail=sum(cs.filter(c=>c.p!==2n&&c.x>m).map(c=>R(1n,c.x)));A(le(tail,add(add(R(2n*b,m-1n),mul(R(2n),high)),R(2n,b))),"tail");tails++}
 }
 const qs=[3n,5n,7n,11n,13n,17n];
 for(let mask=0;mask<64;mask++){const w=qs.filter((_,i)=>mask&(1<<i)).map(q=>R(1n,q-1n)),t=sum(w),E=Array.from({length:w.length+1},()=>R(0n));E[0]=R(1n);for(const q of w)for(let j=w.length;j>=1;j--)E[j]=add(E[j],mul(E[j-1],q));let tp=R(1n),f=1n;for(let j=0;j<=w.length;j++){if(j){tp=mul(tp,t);f*=BigInt(j)}A(le(E[j],R(tp[0],tp[1]*f)),"factorial");weights++}}
 for(const p of [3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n,53n,59n,61n,67n,71n,73n,79n,83n,89n,97n]){let v=p,j=0;do{v=2n*v-1n;j++}while(v%p!==0n&&j<p);A(j<p&&v>p&&v%p===0n,"return");returns++}
 const Q=[3n,5n,7n,11n,13n,19n,23n,59n,67n,127n,8191n,745988807n];A(Q.slice(0,9).reduce((a,b)=>a*b,1n)===25937826915n,"CRT");A(Q.map(q=>q-1n).reduce((a,b)=>a/gcd(a,b)*b,1n)===1948977814443660n,"period");A(25n*(25937826915n+48n*128n+8n*8192n+19n*745988808n)+24n===1002792148699n,"bound");A(41n+1n===2n*3n*7n&&fac(41n).size===1,"countermodel");
 return {knownUPN:5,valuationRows:rows,selectedPaths:paths,tailChecks:tails,symmetricChecks:weights,unitReturns:returns,CRTArithmetic:3,localCountermodel:1};
}
console.log(JSON.stringify(verify()));
