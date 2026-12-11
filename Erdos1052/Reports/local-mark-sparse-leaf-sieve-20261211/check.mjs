function replay(){
  const ok=x=>{if(!x)throw Error("arithmetic regression failed")}, C={smooth_tail:0,rational_gap:0,gap_polynomial:0,crt_error:0,prime_decomposition:0,forest_prefix:0,known_upn:0};
  const denominator=2n**60n*5n**20n;
  for(let m=1;m<=30;m++){
    const U=2n**BigInt(m);let small=0,hi=0n;
    for(let h=1;h<=60;h++)for(let w=0;w<=20;w++){
      const s=2n**BigInt(h)*5n**BigInt(w);
      if(s<4n)continue;
      if(s-1n<=U)small++;
      else hi+=4n*(denominator/s);
    }
    ok(small<=m*(m+1)/2&&hi*U<=BigInt(8*m+13)*denominator);C.smooth_tail++;
  }
  for(let D=1n;D<=80n;D++)for(let N=1n;N<2n*D;N++)for(const g of [2n,5n,7n])for(const M of [1n,2n,3n,5n,10n]){
    const b=g**M,delta=2n*b*D-N*(b+1n);
    if(delta>0n){ok(4n*D*delta>=b+1n);C.rational_gap++;}
  }
  const poly=m=>2n*(m*m+9n*m+13n)+2n;
  for(let m=64n;m<500n;m+=2n){ok(poly(m)<=2n**(m/2n)&&poly(m+2n)<=2n*poly(m));C.gap_polynomial++;}
  for(let A=2;A<42;A+=2)for(let mask=0;mask<32;mask++){
    let d=1,rho=1;[2,3,5,7,11].forEach((p,i)=>{if(mask>>i&1){d*=p;rho*=A%p===0?1:2}});
    for(const Y of [1,Math.floor(d/2)+1,d+3,3*d+7]){
      let n=0;for(let t=1;t<=Y;t++)if((t*(A*t-1))%d===0)n++;
      ok(Math.abs(d*n-Y*rho)<=d*rho);C.crt_error++;
    }
  }
  let spf=Array.from({length:20002},(_,i)=>i);
  for(let p=2;p*p<spf.length;p++)if(spf[p]===p)for(let j=p*p;j<spf.length;j+=p)if(spf[j]===j)spf[j]=p;
  function f(x){let out=new Map();while(x>1){let p=spf[x];out.set(p,(out.get(p)||0)+1);x/=p}return out}
  for(let p=3;p<=20000;p+=2)if(spf[p]===p){
    let a=f(p+1),h=a.get(2);a.delete(2);
    let s=1n,d=1n,u=1n,v=1n,r=1n;
    for(const [q,j] of a){let Q=BigInt(q);if(j===1){d*=Q;r=Q>r?Q:r;}else {s*=Q**BigInt(j);u*=Q**BigInt(j%2?(j-3)/2:j/2);if(j%2)v*=Q;}}
    ok(2n**BigInt(h)*s*d===BigInt(p+1)&&u*u*v*v*v===s);
    const X=2n**BigInt(Math.floor(Math.log2(p)));
    if((2n**BigInt(h))**4n<=X&&s**4n<=X&&a.size)ok(r**BigInt(2*a.size)>=X);
    C.prime_decomposition++;
  }
  for(const pairs of [[[2,1],[3,1]],[[2,2],[3,1],[5,1]],[[2,1],[3,2],[5,1]],[[2,6],[3,1],[5,1],[7,1],[13,1]],[[2,18],[3,1],[5,4],[7,1],[11,1],[13,1],[19,1],[37,1],[79,1],[109,1],[157,1],[313,1]]]){
    let n=1n,prod=1n;for(const [p,e] of pairs){let x=BigInt(p)**BigInt(e);n*=x;prod*=x+1n}ok(prod===2n*n);
    const P=pairs.filter(([p,e])=>p!==2&&e===1).map(([p])=>p), rows=P.map(p=>{const kids=P.filter(q=>(p+1)%q===0);return {p,degree:kids.length,exception:kids.length>0&&(p+1)!==2*kids.reduce((a,b)=>a*b,1)}});
    for(let B=3;B<=320;B++){const R=rows.filter(x=>x.p<=B),L=R.filter(x=>!x.degree).length,K=R.filter(x=>x.exception).length,M=R.filter(x=>x.degree!==1||x.exception).length;ok(M<=2*L+K);C.forest_prefix++}
    C.known_upn++;
  }
  return C;
}
console.log(JSON.stringify(replay()));
