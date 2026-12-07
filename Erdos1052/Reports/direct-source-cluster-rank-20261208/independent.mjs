function independent() {
  const ok=(v,m)=>{if(!v)throw Error(m)},pow=(b,e)=>BigInt(b)**BigInt(e),prod=xs=>xs.reduce((s,x)=>s*x,1n);
  function clog(b,x){let n=0,p=1n;while(p<x){p*=BigInt(b);n++}return n}
  let seed=829601n;function rnd(n){seed=(1103515245n*seed+12345n)%2147483647n;return Number(seed%BigInt(n))}
  let count={skeletons:0,derivatives:0,linearCongruences:0,divisibleLinearSums:0,projectionSize:0,projectionNonzero:0,constructedZeroClusters:0,clusterRelations:0,largeDegenerateProfiles:0};
  for(let t=0;t<1200;t++){
    let beta=t%2?2:5,gamma=7-beta,L=2*(1+rnd(6)),rows=Array.from({length:L},()=>({h:beta===2?2+rnd(10):rnd(8),w:beta===2?rnd(4):2+rnd(4),ch:[]})),roots=[];
    for(let i=0;i<L;){let k=2*(1+rnd((L-i)/2)),ch=Array.from({length:k},(_,j)=>i+j);i+=k;roots.push(rows.length);rows.push({h:beta===2?1:0,w:beta===2?0:1,ch})}
    for(let k=0,N=rnd(8);k<N;k++){let i=rnd(roots.length),ch=[roots.splice(i,1)[0]];if(roots.length&&rnd(2))ch.push(roots.splice(rnd(roots.length),1)[0]);roots.push(rows.length);rows.push({h:beta===2?1:0,w:beta===2?0:1,ch})}
    let depth=Array(L).fill(0),parent=Array(rows.length).fill(-1);for(let i=L;i<rows.length;i++)for(let j of rows[i].ch)parent[j]=i;
    for(let i=0;i<L;i++){let j=i;while(parent[j]>=0){depth[i]++;j=parent[j]}}
    function ev(x){let v=[];for(let i=0;i<rows.length;i++)v.push(i<L?x[i]-1n:2n*prod(rows[i].ch.map(j=>v[j]))-1n);return prod(roots.map(i=>v[i]))}
    ok(ev(Array(L).fill(0n))===1n,"constant one");
    let x=rows.slice(0,L).map(v=>pow(beta,v.h)*pow(gamma,v.w)),m=Math.min(...rows.slice(0,L).map(v=>v.h));
    ok(x.every(v=>v>=4n),"actual-size leaves");
    for(let i=0;i<L;i++){let q=Array(L).fill(0n);q[i]=1n;ok(ev(q)-1n===-pow(2,depth[i]),"derivative");count.derivatives++}
    let lin=x.reduce((s,v,i)=>s+pow(2,depth[i])*v,0n);
    ok((ev(x)-1n+lin)%pow(beta,2*m)===0n,"linear congruence");count.linearCongruences++;
    let R=clog(beta,rows.slice(0,L).reduce((s,v,i)=>s+pow(2,depth[i])*pow(gamma,v.w),0n));
    if(lin%pow(beta,2*m)===0n){ok(m<=L*R,"linear sum bound");count.divisibleLinearSums++}
    if(m>L*R){ok(lin%pow(beta,2*m)!==0n,"large degenerate exclusion");count.largeDegenerateProfiles++}
    let K=rows.slice(L).reduce((s,v)=>s+v.h,0),W=rows.reduce((s,v)=>s+v.w,0),U=K+clog(beta,pow(gamma,W)),D=2*U+2;
    let order=Array.from({length:L},(_,i)=>i).sort((i,j)=>rows[i].h-rows[j].h),y=Array(L).fill(0n),S=0;
    for(let k=0;k<L;k++){let v=ev(y)-1n;ok((v<0n?-v:v)<=pow(beta,D+S),"projection bound");count.projectionSize++;if(k){ok(v!==0n,"projection nonzero");count.projectionNonzero++}let i=order[k];y[i]=x[i];S+=rows[i].h}
    count.skeletons++;
  }
  for(let t=0;t<1000;t++){let beta=t%2?2:5,L=2+rnd(10),c=Array.from({length:L},()=>BigInt(1+rnd(100))),R=clog(beta,c.reduce((s,v)=>s+v,0n)),m=L*R+1+rnd(15),h=[m,...Array.from({length:L-1},()=>m+rnd(150))],v=c.reduce((s,v,i)=>s+v*pow(beta,h[i]),0n);ok(v%pow(beta,2*m)!==0n,"large m");count.largeDegenerateProfiles++}
  for(let t=0;t<1000;t++){let beta=t%2?2:5,terms=[];let blocks=1+rnd(6);for(let j=0;j<blocks;j++){let e=200*j+rnd(20),g=1+rnd(12),c=BigInt(1+rnd(20));terms.push([e,c*pow(beta,g)],[e+g,-c])}let M=terms.reduce((s,[e,c])=>s+(c<0n?-c:c),0n),J=clog(beta,M)+1;terms.sort((a,b)=>a[0]-b[0]);let bins=[];for(let term of terms){if(!bins.length||term[0]-bins.at(-1).at(-1)[0]>=J)bins.push([]);bins.at(-1).push(term)}for(let bin of bins){let m=bin[0][0];ok(bin.reduce((s,[e,c])=>s+c*pow(beta,e-m),0n)===0n,"zero cluster");for(let i=1;i<bin.length;i++){ok(bin[i][0]-bin[i-1][0]<J,"adjacent gap");count.clusterRelations++}count.constructedZeroClusters++}}
  return {count,scope:"Independent synthetic integer controls, not asserted prime labels or exact E endpoints. Leaf multipliers at least4 are essential to strict nonvanishing of partial projections."};
}
console.log(JSON.stringify(independent(),null,2));
