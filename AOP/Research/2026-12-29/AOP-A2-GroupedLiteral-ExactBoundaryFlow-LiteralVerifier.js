/* Independent literal finite-flow certificate validator; no maximum flow computed. */
function verifyA2Flow(o){
 const t=Number(o.t),P=Number(o.P),s=BigInt(o.s),E=BigInt(o.E),h=BigInt(o.h),e=BigInt(o.e),G=BigInt(o.G),a0=BigInt(o.a0),D=h*s*BigInt(P),ep=D>BigInt(t)*E?D-BigInt(t)*E:0n;
 if(!(t>P&&P>=2&&s>0n&&G>=1n&&a0>=0n&&a0<=h-G&&e>=0n&&e<E&&ep<=e))throw Error("parameters");
 const effective=o.effective.map(BigInt),deg=o.degrees.map(BigInt),rem=o.residuals.map(BigInt),B=BigInt(o.bulk);
 if([effective,deg,rem].some(x=>x.length!==t+1))throw Error("donor count");
 const sum=a=>a.reduce((x,y)=>x+y,0n);
 if(sum(effective)!==D||effective[t]!==ep||effective.some((v,j)=>v<0n||v>(j===t?e:E))||deg.some(x=>x<0n)||G*s*BigInt(P)>E||B!==E-G*s*BigInt(P)||sum(rem)!==G*s*BigInt(P)||rem.some((v,j)=>v!==effective[j]-s*deg[j]||v<0n||v>G*s))throw Error("residuals");
 let counts=[0n,0n],dd=Array(t+1).fill(0n),poolBy=new Map;
 for(let g of o.pools){if(poolBy.has(g.id)||![0,1].includes(g.kind)||g.start<0||g.start>=t)throw Error("pool id");
   const chosen=Array.from({length:P-g.kind},(_,i)=>(g.start+i)%t);if(g.kind===1)chosen.push(t);
   if(JSON.stringify(chosen)!==JSON.stringify(g.chosen))throw Error("literal support");
   let n=BigInt(g.mult);if(n<=0n)throw Error("pool multiplicity");counts[g.kind]+=n;for(let k of chosen)dd[k]+=n;poolBy.set(g.id,{chosen,n});
 }
 if(counts[0]!==h-G-a0||counts[1]!==a0||deg.some((v,j)=>v!==dd[j]))throw Error("degrees");
 if(o.flows.length!==t+1)throw Error("flow count");
 let seen=new Set;
 for(const f of o.flows){const j=f.donor;if(!Number.isInteger(j)||j<0||j>t||seen.has(j))throw Error("flow donor");seen.add(j);
   let q=s*deg[j]-B>0n?s*deg[j]-B:0n;
   if(BigInt(f.demand)!==q||BigInt(f.value)!==q)throw Error("demand");
   const col=Array(t+1).fill(0n),rows=new Map;let total=0n;
   for(const x of f.edges){let p=poolBy.get(x.pool),k=x.color,v=BigInt(x.amount);
     if(!Number.isInteger(k)||k<0||k>t||k===j||v<=0n||!p||!p.chosen.includes(j)||p.chosen.includes(k))throw Error("edge eligibility");
     total+=v;col[k]+=v;rows.set(x.pool,(rows.get(x.pool)||0n)+v);
   }
   if(total!==q||col.some((v,k)=>v>rem[k]))throw Error("color demand");
   for(let [id,v] of rows)if(v>s*poolBy.get(id).n)throw Error("pool capacity");
 }
 return {pass:true,G:String(G),a0:String(a0),rows:String(D),bulk:String(B),residual:String(sum(rem)),flowEdges:o.flows.reduce((n,f)=>n+f.edges.length,0)};
}
