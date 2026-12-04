function independent(){
  const counts={};
  function hit(k){counts[k]=(counts[k]||0)+1}
  function assert(x){if(!x)throw Error("independent assertion failed")}
  function powmod(a,n,m){let r=1n;for(;n>0n;n>>=1n,a=a*a%m){if(n&1n)r=r*a%m}return r}
  function prime(q){if(q<2)return false;for(let i=2;i*i<=q;i++)if(q%i===0)return false;return true}
  function smooth(n){let h=0,w=0;while(n%2===0){n/=2;h++}while(n%5===0){n/=5;w++}return [h,w,n]}
  for(let h=1;h<=40;h++){
    const q=(1n<<BigInt(h))-1n;
    for(let m=1;m<=512;m++){
      let n=q*BigInt(m);const bins=Array(h).fill(0);let i=0;
      while(n){bins[i%h]+=Number(n&1n);n>>=1n;i++}
      const weight=bins.reduce((a,b)=>a+b,0);
      while(bins.some(z=>z>1)){
        const j=bins.findIndex(z=>z>1);bins[j]-=2;bins[(j+1)%h]++;
      }
      assert(bins.every(z=>z===1)&&weight>=h);hit("cyclic_multiple")
    }
  }
  for(let h=1;h<=12;h++)for(let A=1;A<=12;A++)for(let B=1;B<=12;B++){
    const q=BigInt(A)*(1n<<BigInt(h))-BigInt(B);
    if(q<=1n||q%2n===0n)continue;
    const K=Math.max(A,B).toString(2).length;
    for(let n=1;n<=80;n++)if(powmod(2n,BigInt(n),q)===q-1n){
      const k=Math.floor((2*n+h)/(2*h)),r=n-k*h;
      const v=r>=0 ? (1n<<BigInt(r))*BigInt(B)**BigInt(k)+BigInt(A)**BigInt(k) : BigInt(B)**BigInt(k)+(1n<<BigInt(-r))*BigInt(A)**BigInt(k);
      assert(v>0n&&v%q===0n&&h*(h-4-2*K)<=2*K*n);hit("affine_positive_multiple")
    }
  }
  for(let q=3;q<=100000;q+=2)if(prime(q)){
    let t=q-1;while(t%2===0)t/=2;
    if(powmod(2n,BigInt(t),BigInt(q))!==BigInt(q-1))continue;
    assert(q%8===1||q%8===3);hit("odd_source_prime");
    if(q===3||q%3!==1)continue;
    const [j,u,r]=smooth(q+1);assert(j<=2);
    if(r===1){assert(u>=1);hit("charged_leaf")}
    else if(r>5&&prime(r)&&r%3===1){const [h,w,left]=smooth(r+1);if(left===1){assert(u+w>=1);hit("charged_unary")}}
  }
  for(let X=1;X<=10000;X++){
    const x=BigInt(X),A=3n+21n*x,C=2n*A+12n*x*x;
    assert((C-A)**2n>=12n*x*x*C);hit("polynomial_cap")
  }
  assert(prime(41)&&prime(101)&&powmod(2n,50n,41n)===40n&&powmod(2n,50n,101n)===100n);hit("five_cap")
  for(let s=1;s<400;s+=2){
    const x=1n<<BigInt(s),y=1n<<BigInt((s+1)/2);
    assert((x+y+1n)*(x-y+1n)===(1n<<BigInt(2*s))+1n);
    if(s>=7)assert(x-y+1n>25n);hit("signed_split")
  }
  return {status:"PASS",counts,total:Object.values(counts).reduce((a,b)=>a+b,0),scope:"exact regressions, not a universal proof or H2 witness"}
}
console.log(JSON.stringify(independent(),null,2));
