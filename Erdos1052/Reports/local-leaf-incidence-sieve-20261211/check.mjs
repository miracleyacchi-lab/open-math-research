// Exact arithmetic regressions. Synthetic leaf sets are not UPNs.
function replay(){
  const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
  const frac=(a,b=1n)=>{let g=gcd(a,b);return [a/g,b/g]};
  const add=(u,v)=>frac(u[0]*v[1]+v[0]*u[1],u[1]*v[1]);
  const mul=(u,v)=>frac(u[0]*v[0],u[1]*v[1]);
  const eq=(u,v)=>u[0]===v[0]&&u[1]===v[1];
  const le=(u,v)=>u[0]*v[1]<=v[0]*u[1];
  const f=n=>{let m=new Map();for(let p=2n;p*p<=n;p++){while(n%p===0n){m.set(p,(m.get(p)||0)+1);n/=p}}if(n>1n)m.set(n,1);return m};
  const ps=N=>Array.from({length:N-2},(_,i)=>i+3).filter(p=>{for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true});
  const w=a=>[...f(BigInt(a)).keys()].filter(p=>p>2n).reduce((u,p)=>mul(u,frac(p-1n,p-2n)),frac(1n));
  const h=d=>{let ff=f(BigInt(d));if(ff.has(2n)||[...ff.values()].some(e=>e>1))return frac(0n);return [...ff.keys()].reduce((u,p)=>mul(u,frac(1n,p-2n)),frac(1n))};
  const assert=x=>{if(!x)throw Error("arithmetic regression failed")};
  let c={divisor:0,harmonic:0,crt:0,partition:0,known:0};
  let arr=Array.from({length:513},()=>frac(0n));
  for(let d=1;d<=512;d++){let hd=h(d);for(let a=d;a<=512;a+=d)arr[a]=add(arr[a],hd)}
  for(let a=1;a<=512;a++){assert(eq(arr[a],w(a)));c.divisor++}
  for(let z of [2,3,8,16,31,64,127,256,512]){
    let H=[frac(0n)];for(let k=1;k<=z;k++)H.push(add(H[k-1],frac(1n,BigInt(k))));
    let x=frac(0n),y=frac(0n);
    for(let a=1;a<=z;a++){x=add(x,mul(w(a),frac(1n,BigInt(a))));y=add(y,mul(mul(h(a),frac(1n,BigInt(a))),H[Math.floor(z/a)]))}
    assert(eq(x,y)&&le(x,mul(frac(2n),H[z])));c.harmonic++;
  }
  for(let a=2;a<=64;a+=2)for(let d of [3,5,7,15,21,35,105]){let n=0;for(let r=0;r<d;r++)if(r*(a*r-1)%d===0)n++;let m=[...f(BigInt(d)).keys()].reduce((u,p)=>u*(BigInt(a)%p===0n?1:2),1);assert(n===m);c.crt++}
  for(let X of [32,64,128,256,512,1024])for(let mod of [2,3,5,7]){
    let pp=ps(2*X+1),H=new Set(pp.filter(q=>q%mod!==1)),L=pp.filter(p=>p<=2*X&&!H.has(p)&&[...f(BigInt(p+1)).keys()].every(q=>q===2n||H.has(Number(q))));
    let inc=new Map([...H].map(q=>[q,L.filter(p=>(p+1)%q===0).length]));
    for(let g of [1,2,4,8]){let poor=[...H].filter(q=>inc.get(q)<=g), contaminated=L.filter(p=>poor.some(q=>(p+1)%q===0));
      for(let Z of [2,4,8]){let small=contaminated.filter(p=>poor.some(q=>q<=Math.floor(X/Z)&&(p+1)%q===0));assert(small.length<=g*Math.floor(X/Z));for(let p of contaminated.filter(p=>!small.includes(p)))assert(poor.some(q=>q>Math.floor(X/Z)&&(p+1)%q===0&&(p+1)/q<=3*Z&&(p+1)/q%2===0));c.partition++}
    }
  }
  for(let n of [6n,60n,90n,87360n,146361946186458562560000n]){let ff=f(n);assert([...ff].reduce((u,[p,e])=>u*(p**BigInt(e)+1n),1n)===2n*n);let ord=[...ff].filter(([p,e])=>p>2n&&e===1).map(([p])=>p),L=ord.filter(p=>ord.every(q=>(p+1n)%q!==0n));
    for(let t of [10n,100n,1000n,10000000n]){let ls=L.filter(p=>p<=t),a=ls.reduce((u,p)=>u*(p+1n),1n),v=1n;
      for(let [q,e] of ff)if(q>2n&&e>=2){let m=ls.filter(p=>(p+1n)%q===0n).length;assert(m<=e);v*=q**BigInt(m)}assert(a%v===0n);c.known++}
  }
  return c;
}
console.log(JSON.stringify(replay()));
