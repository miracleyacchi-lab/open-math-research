function audit(){
  const counts={carryProfiles:0,nontrivialCarries:0,carryMergeCertificates:0,treeProfiles:0,subsetTerms:0,separatedValuations:0,deepMinimumLeafCases:0,smallestLeaf3Direct:0,exactLocalPrimeTrees:0,highAttachmentCongruences:0,sourceChecks:0};
  let seed=1052202612042211n;
  const rnd=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number((seed>>7n)%BigInt(n))};
  const ck=(ok,s)=>{if(!ok)throw Error(s)},sum=a=>a.reduce((s,x)=>s+x,0),prod=a=>a.reduce((s,x)=>s*x,1n),pow=n=>1n<<BigInt(n);
  function v2(x){ck(x!==0n,"nonzero");if(x<0n)x=-x;let k=0;while((x&1n)===0n){x>>=1n;k++}return k}
  function carry(rs,ds){
    ck(rs.length===ds.length&&rs.length>0&&new Set(rs).size===rs.length&&rs.every(r=>r>=3&&r%2===1),"odd distinct");
    let r=Math.min(...rs),w=rs.map((x,i)=>x+ds[i]),d=Math.min(...w),S=w.reduce((s,x)=>s+pow(x),0n),v=v2(S);
    ck(v>=d&&v<=Math.max(d,2*d-r-2),"carry bound");counts.carryProfiles++;
    if(v>d){
      const below=w.filter(x=>x<v);
      ck(below.length>=v-d+1&&2*below.length<=v-r,"carry count");counts.nontrivialCarries++;
      // Explicit binary merge certificate: a selected token at the least
      // exponent must pass at least v-d pairwise merges before reaching v.
      let buckets=new Map(),tracked=0;
      for(let i=0;i<below.length;i++){let a=buckets.get(below[i])||[];a.push({marked:i===below.indexOf(d),size:1});buckets.set(below[i],a)}
      for(let k=d;k<v;k++){
        let a=buckets.get(k)||[];ck(a.length%2===0,"zero bit");
        let b=buckets.get(k+1)||[];
        for(let j=0;j<a.length;j+=2){let z={marked:a[j].marked||a[j+1].marked,size:a[j].size+a[j+1].size};if(z.marked)tracked++;b.push(z)}
        buckets.set(k+1,b);
      }
      const z=(buckets.get(v)||[]).find(a=>a.marked);ck(z&&tracked===v-d&&z.size>=v-d+1,"marked merges");counts.carryMergeCertificates++;
    }
    return {d,v,r};
  }
  const base=[3,5,7,9,11,13];
  for(let m=1;m<5**base.length;m++){
    let x=m,rs=[],ds=[];
    for(const r of base){let j=x%5;x=Math.floor(x/5);if(j){rs.push(r);ds.push(j)}}
    carry(rs,ds);
  }
  for(let i=0;i<4000;i++){
    let N=1+rnd(14),pool=new Set();while(pool.size<N)pool.add(3+2*rnd(120));
    carry([...pool],Array.from({length:N},()=>1+rnd(120)));
  }
  function tree(rs,forceDirect3){
    const L=rs.length,children=[],leafIds=[];
    const add=ch=>{let v=children.length;children.push(ch);return v};
    for(let i=0;i<L;i++)leafIds.push(add([]));
    let next=0,front=[];
    if(forceDirect3)next=2;
    while(next<L){let size=2;if(next+4<=L&&rnd(3)===0)size=4;let node=add(leafIds.slice(next,next+size));next+=size;
      for(let k=0;k<rnd(4);k++)node=add([node]);front.push(node)}
    while(front.length>1){let k=2+rnd(Math.min(3,front.length-1));front.push(add(front.splice(0,k)));if(rnd(3)===0)front.push(add([front.pop()]))}
    let root=forceDirect3?add([leafIds[0],leafIds[1],...front]):front[0];
    if(!forceDirect3){let steps=rnd(7);for(let i=0;i<steps;i++)root=add([root])}
    ck(root!==undefined,"nonempty");
    const values=[],parents=Array(children.length).fill(-1),anc=[];
    for(let i=0;i<children.length;i++){
      for(const c of children[i])parents[c]=i;
      if(i<L)values[i]=pow(rs[i])-1n;
      else{ck(children[i].length>0&&children[i].filter(c=>c<L).length%2===0,"unit core");values[i]=2n*prod(children[i].map(c=>values[c]))-1n}
    }
    for(let i=0;i<L;i++){let a=[];for(let j=parents[i];j>=0;j=parents[j])a.push(j);anc.push(a)}
    let total=0n,linear=0n,d=Infinity;
    for(let i=0;i<L;i++){let w=rs[i]+anc[i].length;linear+=pow(w);d=Math.min(d,w)}
    let r=Math.min(...rs),dr=anc[rs.indexOf(r)].length;
    for(let mask=1;mask<2**L;mask++){
      let A=new Set(),s=0,size=0;
      for(let i=0;i<L;i++)if(mask&(1<<i)){s+=rs[i];size++;for(let j of anc[i])A.add(j)}
      if(size>=2)ck(s+A.size>=d+r,"nonlinear valuation");
      total+=(size%2?-1n:1n)*pow(s+A.size);counts.subsetTerms++;
    }
    ck(values[root]-1n===total,"exact unit polynomial");counts.treeProfiles++;
    if(r>=3){
      let x=carry(rs,anc.map(a=>a.length));
      if(dr<=r+1){ck(v2(values[root]-1n)===x.v&&x.v<=r+dr+Math.max(0,dr-2),"separated valuation");counts.separatedValuations++}
      else counts.deepMinimumLeafCases++;
    }else if(dr===1){ck(v2(values[root]-1n)===3,"3-direct");counts.smallestLeaf3Direct++}
    const B=26;
    if(r>=B){for(let i=L;i<values.length;i++)ck(values[i]%pow(B)===1n,"high attachment");counts.highAttachmentCongruences++}
  }
  for(let i=0;i<600;i++){
    let L=2*(1+rnd(5)),r0=i%4===0?27:3,pool=new Set();while(pool.size<L)pool.add(r0+2*rnd(45));
    tree([...pool],false);
  }
  for(let i=0;i<120;i++){let L=2*(1+rnd(5)),pool=new Set([2]);while(pool.size<L)pool.add(3+2*rnd(30));tree([...pool],true)}
  // Genuine small local prime trees (not claimed to be whole balances):
  // enumerate distinct Mersenne primes from exponents 2,3,5,7,13.
  function isPrime(n){if(n<2n)return false;if(n%2n===0n)return n===2n;for(let d=3n;d*d<=n;d+=2n)if(n%d===0n)return false;return true}
  const exps=[2,3,5,7,13];
  for(let i=0;i<exps.length;i++)for(let j=i+1;j<exps.length;j++){
    let r=exps[i],s=exps[j],p=2n*(pow(r)-1n)*(pow(s)-1n)-1n;
    ck(isPrime(pow(r)-1n)&&isPrime(pow(s)-1n),"Mersenne leaves");
    if(!isPrime(p))continue;
    for(let depth=1;depth<=9;depth++){
      ck(v2(p-1n)===r+depth,"prime broom valuation");counts.exactLocalPrimeTrees++;
      for(let n=1;n<=40;n++)if((pow(n)+1n)%p===0n){let k=v2(BigInt(n));if(k>=3)ck(v2(p-1n)>=k+2,"actual root order");counts.sourceChecks++}
      let q=2n*p-1n;if(q>100000000000n||!isPrime(q))break;p=q;
    }
  }
  return {status:"PASS",counts,scope:"Exact finite tests of the carry-count inequality and unit-core multiaffine expansion, including genuine local prime trees. Synthetic exponent profiles need not give prime labels; no full H2 solution claimed."};
}
console.log(JSON.stringify(audit(),null,2));
