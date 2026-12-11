function check(){
 const assert=x=>{if(!x)throw Error("check failed")};
 const ps=[2,3,5,7,11];let crt=0,euler=0,valuation=0,discard=0;
 for(let mask=0;mask<16;mask++){
  const extra=p=>p!==2&&((mask>>(ps.indexOf(p)-1))&1)!==0;
  for(let submask=1;submask<32;submask++){
   let d=1,rs=[0];
   for(let j=0;j<5;j++)if(submask>>j&1){let p=ps[j],out=[];for(const r of rs)for(let k=0;k<p;k++){let x=r+k*d;if(x%p===0||(extra(p)&&x%p===p-1))out.push(x)}rs=out;d*=p}
   let rho=ps.reduce((r,p,j)=>submask>>j&1?r*(extra(p)?2:1):r,1);assert(rs.length===rho);
   for(let X of [1,17,113]){let a=0;for(const r of rs)a+=Math.floor((2*X-r)/d)-Math.floor((X-r)/d);assert(Math.abs(a*d-X*rho)<=rho*d);crt++}
  }
  let num=1n,den=1n,bn=1n,bd=1n;
  for(const p of ps){num*=BigInt(p-(extra(p)?2:1));den*=BigInt(p);bn*=BigInt(p-1);bd*=BigInt(p);if(extra(p)){bn*=BigInt(p-2);bd*=BigInt(p-1)}}
  assert(num*bd===bn*den);euler++;
 }
 const factor=n=>{let F=new Map();for(let q=2n;q*q<=n;q++)while(n%q===0n){F.set(Number(q),(F.get(Number(q))||0)+1);n/=q}if(n>1n)F.set(Number(n),1);return F};
 for(const n of [6n,60n,90n,87360n,146361946186458562560000n]){
  const F=factor(n);assert([...F].reduce((v,[p,f])=>v*(BigInt(p)**BigInt(f)+1n),1n)===2n*n);
  const P=[...F].filter(([p,f])=>p>2&&f===1).map(x=>x[0]);const R=[...F].filter(([p,f])=>p>2&&f>=2).map(x=>x[0]);
  for(const S of [P,P.filter(p=>P.every(q=>(p+1)%q!==0))]){
   const m=new Map();for(const p of S)for(const [q] of factor(BigInt(p+1)))if(q>2)m.set(q,(m.get(q)||0)+1);
   for(const [q,k] of m){assert(F.has(q)&&k<=F.get(q));valuation++}
   for(const y of [3,5,7,11,31,127])for(const g of [1,2,4]){
    const rich=new Set(R.filter(q=>q<=y&&(m.get(q)||0)>g));
    const poor=[...m.keys()].filter(q=>q<=y&&!rich.has(q));
    const dropped=S.filter(p=>poor.some(q=>(p+1)%q===0));
    assert(dropped.length<=y*g);discard++
   }
  }
 }
 return {crt,euler,valuation,discard}
}
console.log(JSON.stringify(check()));
