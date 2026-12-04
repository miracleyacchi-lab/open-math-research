// Independent BigInt audit. Run with node independent.mjs.
function audit(){
  const assert=(ok,m)=>{if(!ok)throw Error(m)};
  const v2=n=>{if(n===0n)throw Error("zero");if(n<0)n=-n;let v=0;while(n%2n===0n){v++;n/=2n}return v};
  const mod=(n,M)=>(n%M+M)%M;
  const pow=(x,n,M)=>{let y=1n;x=mod(x,M);while(n){if(n&1n)y=y*x%M;x=x*x%M;n>>=1n}return y};
  const norm=x=>mod(x,4n)===1n?x:-x;
  const prime=n=>{if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true};
  const count={subset_basis:0,shallow_subset_basis:0,depth_two_profiles:0,depth_two_unequal:0,depth_two_ties:0,actual_budget_implications:0,mixed_length_profiles:0,integer_labels:0,path_telescope:0,root_repairs:0,lte:0};
  // Independently enumerate the products of ALL subsets, rather than lifting the target.
  for(let B=3;B<=16;B++){
    let M=1n<<BigInt(B),s=[1n];
    for(let t=2;t<B;t++){let g=1n-(1n<<BigInt(t));s=s.concat(s.map(x=>mod(x*g,M)))}
    s=s.concat(s.map(x=>mod(-x,M)));
    assert(s.length===Number(M/2n)&&new Set(s).size===s.length&&s.every(x=>x%2n===1n),"long basis");
    count.subset_basis+=s.length;
  }
  for(const L of [4,12,60,420])for(let B=3;B<=12;B++){
    let M=1n<<BigInt(B),s=[1n];
    for(let t=2;t<B;t++){
      let u=t<L+1?1:1+L*Math.floor((t-1)/L),v=u===1?2:u;
      let g=norm(-(1n+(1n<<BigInt(u)))),b=pow(g,1n<<BigInt(t-v),M);
      assert(mod(b-1n,1n<<BigInt(t+1))===1n<<BigInt(t),"shallow lift");
      s=s.concat(s.map(x=>mod(x*b,M)));
    }
    s=s.concat(s.map(x=>mod(-x,M)));
    assert(new Set(s).size===Number(M/2n),"shallow all targets");count.shallow_subset_basis+=s.length;
  }
  const hs=[3,5,7,13,17,19,31];
  for(let mask=0;mask<3**hs.length;mask++){
    let c=mask,m=0,H=3,Q=-3n,D=1000,direct=[],chain=[];
    for(let h of hs){let x=c%3;c=Math.floor(c/3);if(x===1){direct.push(h);H+=h;D=Math.min(D,h);Q*=1n-(1n<<BigInt(h))}else if(x===2){chain.push(h);H+=h+1;m++;D=Math.min(D,h+1);Q*=(1n<<BigInt(h+1))-3n}}
    let d0=2+v2(BigInt(m+1)),v=v2(Q-1n);
    if(d0!==D){assert(v===Math.min(D,d0),"unequal valuation");count.depth_two_unequal++}else{assert(v>D,"equal valuation");count.depth_two_ties++}
    for(let k=3;k<=16;k++)if(H<=2**k&&v>=k+1){assert(m%2===1&&D===d0&&(d0%2?direct.includes(d0):chain.includes(d0-1)),"forced minimum");count.actual_budget_implications++}
    count.depth_two_profiles++;
  }
  for(let mask=0;mask<5**hs.length;mask++){
    let c=mask,Q=-3n,m1=0;
    for(let h of hs){let x=c%5;c=Math.floor(c/5);if(x===1)Q*=1n-(1n<<BigInt(h));else if(x>=2){let j=x-1;if(j===1)m1++;Q*=1n+(1n<<BigInt(j))*((1n<<BigInt(h))-2n)}}
    assert((mod(Q,8n)===1n)===(m1%2===1),"all depths mod 8");count.mixed_length_profiles++;
  }
  for(let j=1;j<=16;j++)for(let m=1;m<=128;m++){assert(v2((1n-(1n<<BigInt(j+1)))**BigInt(m)-1n)===j+1+v2(BigInt(m)),"LTE");count.lte++}
  // Construct explicit integer labels for all bit generators and check actual rows.
  const examples=[];
  for(const [M,L] of [[15,8],[105,48],[1155,480]])for(const B of [8,16,26,42]){
    let seen=new Set(),roots=[],h=1+Math.ceil((B*B-1)/L)*L,H=0;
    for(let j=0;j<=B-2;j++){
      while(!prime(h))h+=L;
      let p=(1n<<BigInt(h))-1n,base=p,num=1n,den=1n;
      H+=h+j;
      for(let i=0;i<=j;i++){
        if(i){let old=p;p=2n*p-1n;assert(p+1n===2n*old,"row")}
        assert(p%BigInt(M)===1n&&v2(p-1n)===i+1&&!seen.has(p),"labels");
        seen.add(p);count.integer_labels++;
        num*=p+1n;den*=p;
      }
      assert(num*p===den*(1n<<BigInt(h+j)),"telescope");
      assert(p===1n+(1n<<BigInt(j))*(base-1n),"formula");
      roots.push(p);h+=L;count.path_telescope++;
    }
    // Repair an arbitrary child product by the direct greedy check on these exact labels.
    let modulus=1n<<BigInt(B);
    for(let C of [3n,7n,13n,3n*7n,5n*11n]){
      let x=C;
      if(mod(x,4n)!==1n)x*=roots[0];
      for(let t=2;t<B;t++)if(mod(x,1n<<BigInt(t+1))!==1n)x=x*roots[t-1]%modulus;
      assert(mod(2n*x-1n,2n*modulus)===1n,"root repair");count.root_repairs++;
    }
    examples.push({M,B,all_basis_charge:H,labels:seen.size});
  }
  return {status:"INDEPENDENT_EXACT_CHECKS_PASSED",scope:"integer labels and arithmetic implications only; not actual H2 solutions",count,examples};
}
console.log(JSON.stringify(audit(),null,2));
