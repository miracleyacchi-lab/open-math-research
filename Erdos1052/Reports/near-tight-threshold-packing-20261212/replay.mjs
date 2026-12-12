// Exact compact packing replay. Synthetic arithmetic, not UPNs.
const result=(function replay(){
  let count=0,nonempty=0,geom=0,pairs=0;
  const assert=x=>{if(!x)throw Error("regression failed")};
  for(let s=0;s<=4;s++)for(let eps=0;eps<=1;eps++){
    const t0=2*s+eps+3,T=t0+12;
    for(let mask=0;mask<(1<<13);mask++){
      const ts=[];for(let i=0;i<13;i++)if(mask>>i&1)ts.push(t0+i);
      let sum=0,ok=true;
      for(let j=0;j<ts.length;j++){if(j&&sum>ts[j]+s+eps){ok=false;break}sum+=ts[j]}
      if(!ok)continue;
      count++;if(ts.length)nonempty++;
      if(ts.length>=2)assert((1n<<BigInt(ts.length-2))*BigInt(t0-s-eps)<=BigInt(T));
    }
  }
  for(const b of [2n,5n,7n])for(const m of [2,3,4])for(const s of [1,2,5,12]){
    const L=s+m+6,t0=2*s+22+4*m;
    const D=(64n*16n*4n**BigInt(m)*b**BigInt(s))**2n;
    assert(b**BigInt(t0)>D+1n);
    const hs=Array.from({length:9},(_,j)=>t0*2**j),T=hs[8];
    let sum=0;for(const t of hs){assert(sum<=t+s);sum+=t}
    for(let i=0;i<hs.length;i++)for(let j=i+1;j<hs.length;j++){assert(hs[j]>=hs[i]+L);pairs++}
    assert(2**(hs.length-2)*(t0-s)<=T);geom++;
  }
  return {abstract_packing_profiles:count,nonempty_abstract_profiles:nonempty,geometric_profiles:geom,geometric_separation_pairs:pairs};
})();
console.log(JSON.stringify(result));
