// Independent BigInt implementation. Lucas-Lehmer is a deterministic theorem input.
function audit() {
  const K=512, B=2*K+2, mod=1n<<BigInt(B);
  const prime=new Uint8Array(B).fill(1);prime[0]=prime[1]=0;
  for(let i=2;i*i<B;i++)if(prime[i])for(let j=i*i;j<B;j+=i)prime[j]=0;
  let rs=[],LL=0;
  for(let r=2;r<B;r++)if(prime[r]){
    LL++;let n=(1n<<BigInt(r))-1n,s=4n;
    for(let i=0;i<r-2;i++)s=(s*s-2n)%n;
    if(r===2||s===0n)rs.push(r);
  }
  const pow2=[];let power=5n;
  for(let j=0;j<B-2;j++){pow2.push(power);power=power*power%mod;}
  const logs=rs.map(r=>{
    let z=(mod+1n-(1n<<BigInt(r)))%mod,x=0n;
    for(let j=0;j<B-2;j++)if(z%(1n<<BigInt(j+3))!==1n){z=z*pow2[j]%mod;x+=1n<<BigInt(j);}
    if(z!==1n)throw Error('lift');return x;
  });
  const N=1<<(rs.length-1), all=[];
  // Enumerate every low subset, forced exponent 2. Use a different lifting and mask enumeration.
  for(let mask=0;mask<N;mask++){
    let x=logs[0],mx=2;
    for(let j=1;j<rs.length;j++)if(mask&(1<<(j-1))){x+=logs[j];mx=rs[j];}
    all.push([x,mx]);
  }
  let rows=[],checks=0;
  for(let k=3;k<=K;k++){
    let b=k===3?7:2*k+2, modulus=1n<<BigInt(b-2), low=null,count=0,seen=new Set();
    for(const [x,mx] of all)if(mx<b){
      const z=x%modulus;count++;seen.add(z.toString());if(low===null||z<low)low=z;
    }
    if(seen.size!==count||low<(1n<<BigInt(k-1)))throw Error('survivor '+k);
    checks+=count;rows.push([k,b,count,low.toString(),low.toString(2).length]);
  }
  return {LL_indices:LL,mersenne_exponents:rs,subset_checks:checks,rows,last_minimum:rows.at(-1)[3],last_minimum_bitlength:rows.at(-1)[4]};
}
console.log(JSON.stringify(audit()));
