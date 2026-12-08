// Actual small E controls only, not a proof of the multiband theorem.
function audit(){
 const prod=a=>a.reduce((x,y)=>x*y,1n),gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
 const assert=(c,m)=>{if(!c)throw Error(m)};
 let counts={knownE:0,selectedSourceForests:0,thresholdCuts:0,orderedBands:0,bandProducts:0,bandMultiplierChecks:0,lowerChildChecks:0,lowerSubtreeDisjointChecks:0};
 for(const [a,e,ls] of [[2,1,[3]],[6,1,[3,7,13]],[18,4,[3,7,11,13,19,37,79,109,157,313]]]){
  const ps=ls.map(BigInt),sources=[2n**BigInt(a)+1n,5n**BigInt(e)+1n];
  assert(prod(sources)*prod(ps.map(p=>p+1n))===2n**BigInt(a+1)*5n**BigInt(e)*prod(ps),"E");counts.knownE++;
  for(const src of sources){
   let D=[],parent=[];
   function walk(p,i){let j=D.length;D.push(p);parent.push(i);for(const q of ps)if((p+1n)%q===0n)walk(q,j);}
   for(const p of ps)if(src%p===0n)walk(p,-1);
   if(!D.length)continue;counts.selectedSourceForests++;
   const ys=[0n,...D.slice().sort((p,q)=>p<q?-1:1)],I=D.map((_,i)=>i);
   let cuts=ys.map(y=>{const U=I.filter(i=>D[i]>y),num=src*prod(U.map(i=>D[i]+1n)),den=prod(U.map(i=>D[i]));assert(num%den===0n,"cut");counts.thresholdCuts++;return {y,U,L:num/den}});
   for(let i=0;i<cuts.length;i++)for(let j=i+1;j<cuts.length;j++)for(let k=j+1;k<cuts.length;k++){
    const c0=cuts[i],c1=cuts[j],c2=cuts[k],U0=c0.U;
    const B=c1.U.filter(v=>!c2.U.includes(v)),roots=B.filter(v=>!B.includes(parent[v]));
    if(!B.length)continue;
    const m0=v=>(D[v]+1n)/prod(U0.filter(w=>parent[w]===v).map(w=>D[w]));
    const mB=v=>(D[v]+1n)/prod(B.filter(w=>parent[w]===v).map(w=>D[w]));
    const G=gcd(c1.L,c2.L),R=prod(roots.map(v=>D[v])),N=prod(B.map(mB));
    assert(c1.L/G===N&&c2.L/G===R&&gcd(R,N)===1n,"reduced band");
    counts.orderedBands++;counts.bandProducts++;
    let used=new Set();
    for(const v of B){
     const low=U0.filter(w=>parent[w]===v&&!B.includes(w));
     assert(low.every(w=>D[w]<=c1.y),"lower child");
     assert(mB(v)===m0(v)*prod(low.map(w=>D[w])),"adjusted multiplier");
     counts.bandMultiplierChecks++;
     for(const w of low){
      counts.lowerChildChecks++;
      function mark(t){assert(!used.has(t),"disjoint subtree");used.add(t);counts.lowerSubtreeDisjointChecks++;for(const z of U0)if(parent[z]===t)mark(z);}
      mark(w);
     }
    }
   }
  }
 }
 return counts;
}
const a=audit(),b=audit();if(JSON.stringify(a)!==JSON.stringify(b))throw Error("repeat");console.log(JSON.stringify(a,null,2));
