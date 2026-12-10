function verify(){
 const A=(x,m)=>{if(!x)throw Error(m)},B=BigInt,ip=xs=>xs.reduce((a,b)=>a*b,1n);
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 function F(a,b){const g=gcd(a,b);return[a/g,b/g]}
 function fac(n){let f=new Map();for(let p=2;p*p<=n;p++)while(n%p===0){f.set(p,(f.get(p)||0)+1);n/=p}if(n>1)f.set(n,1);return f}
 function sets(xs){return Array.from({length:2**xs.length},(_,m)=>xs.filter((_,i)=>m&(1<<i)))}
 function comb(xs,k){let out=[];function rec(i,v){if(v.length===k){out.push(v);return}for(let j=i;j<=xs.length-(k-v.length);j++)rec(j+1,v.concat(xs[j]))}rec(0,[]);return out}
 function reach(U,start,edge,rev=false){let z=new Set([start]),todo=[start];for(let i=0;i<todo.length;i++)for(const p of U){if(!z.has(p)&&(rev?edge(p,todo[i]):edge(todo[i],p))){z.add(p);todo.push(p)}}return z}
 function canonical(cuts,q){let v=null,ms=[];for(const t of cuts)if(t.U.includes(q)){if(v===null||t.D<v){v=t.D;ms=[t]}else if(t.D===v)ms.push(t)}const U=ms[0].U.filter(p=>ms.every(t=>t.U.includes(p)));A(ms.some(t=>t.U.length===U.length&&U.every(p=>t.U.includes(p))),"intersection minimizer");return{U,D:v}}
 let c={knownUPNs:0,actualOddCuts:0,cutIncidenceChecks:0,tupleNumeratorDivisibility:0,tupleDenominatorDivisibility:0,uniformTwoCutBound:0,canonicalStrongConnectivity:0,actualAssignments:0,assignmentCutChecks:0,hubProfiles:0,feedbackCutChecks:0,feedbackMinimizerChecks:0,discardedRootProducts:0,syntheticGraphs:0,syntheticCanonicalCuts:0,syntheticLaminarPairs:0,integerLogBoundControls:0};
 for(const es of [{2:1,3:1},{2:2,3:1,5:1},{2:1,3:2,5:1},{2:6,3:1,5:1,7:1,13:1},{2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}]){
   const ps=Object.keys(es).map(Number).sort((a,b)=>a-b),odd=ps.filter(p=>p!==2);
   const x=new Map(ps.map(p=>[p,B(p)**B(es[p])])),fs=new Map(ps.map(p=>[p,fac(Number(x.get(p)+1n))]));
   const v=(p,q)=>fs.get(p).get(q)||0,edge=(p,q)=>v(p,q)>0;
   A(ip(ps.map(p=>x.get(p)+1n))===2n*ip(ps.map(p=>x.get(p))),"balance");
   for(const p of ps)A(ps.reduce((n,q)=>n+v(q,p),0)===es[p]+Number(p===2),"valuation");
   const cut=U=>{const D=ip(U.map(p=>B(p)**B(ps.filter(q=>!U.includes(q)).reduce((n,q)=>n+v(q,p),0))));const [N,D0]=F(ip(U.map(p=>x.get(p)+1n)),ip(U.map(p=>x.get(p))));A(D===D0,"cut denominator");return{U,N,D}};
   const cuts=sets(odd).map(cut);
   const tuples=[];for(let j=1;j<=Math.min(3,odd.length);j++)for(const I of comb(odd,j)){let rows=odd.filter(s=>I.every(q=>v(s,q)>0));if(rows.length)tuples.push({I,rows})}
   for(const t of cuts.filter(t=>t.U.length)){
     const {U,D,N}=t;A(D>=3n&&D%2n===1n&&N>D&&N<2n*D,"cut fraction");
     A((1n<<B(U.length))<=N,"binary budget");c.actualOddCuts++;
     for(const {I,rows} of tuples){
       const inside=I.filter(q=>U.includes(q)),outside=I.filter(q=>!U.includes(q));if(!inside.length)continue;
       const inRows=rows.filter(s=>U.includes(s)),outRows=rows.filter(s=>!U.includes(s));
       const P=ip(inside.map(B)),Q=ip(outside.map(B));
       A(N%(2n*Q)**B(inRows.length)===0n,"numerator incidence");
       A(D%P**B(outRows.length)===0n,"denominator incidence");
       A(2n**B(rows.length)<D*D,"two cut bound");
       c.cutIncidenceChecks++;c.tupleNumeratorDivisibility++;c.tupleDenominatorDivisibility++;c.uniformTwoCutBound++;
     }
   }
   const cans=new Map(odd.map(q=>[q,canonical(cuts,q)]));
   for(const q of odd){const {U}=cans.get(q);A(reach(U,q,edge).size===U.length&&reach(U,q,edge,true).size===U.length,"actual SCC");c.canonicalStrongConnectivity++}
   // Arbitrary assignments of one actual odd target to each odd supplier.
   const rows=odd.map(s=>({s,targets:odd.filter(q=>edge(s,q))})).filter(z=>z.targets.length);
   for(let k=0;k<12;k++){
     const assignments=rows.map((z,i)=>({s:z.s,q:z.targets[(k+3*i)%z.targets.length]}));
     for(const {U,D}of cuts){const kIn=assignments.filter(z=>U.includes(z.q)).length;A(2n**B(kIn)<=D*D,"simultaneous half-unit cut feasibility");c.assignmentCutChecks++}
     c.actualAssignments++;
   }
   const split=odd.filter(q=>ps.filter(p=>edge(p,q)).length>=2);
   const extra=odd.filter(q=>!split.includes(q)).slice(0,3);
   let profiles=sets(extra).map(E=>[2,...split,...E].sort((a,b)=>a-b));
   if(ps.includes(5)&&odd.every(q=>q===5||es[q]===1)&&!profiles.some(H=>H.length===2&&H.includes(5)))profiles.push([2,5]);
   for(const hubs of profiles){
     const Hs=new Set(hubs),ho=hubs.filter(q=>q!==2),parent=new Map();
     for(const q of odd.filter(q=>!Hs.has(q))){
       const s=ps.filter(p=>edge(p,q));A(s.length===1&&v(s[0],q)===es[q],"unsplit");
       if(s[0]!==2)A(x.get(s[0])>=2n*x.get(q)-1n,"odd descent");
       parent.set(q,s[0]);
     }
     function block(q){while(!Hs.has(q))q=parent.get(q);return q}
     for(const J of sets(ho).filter(j=>j.length)){
       const U0=odd.filter(p=>J.includes(block(p))),keep=new Set(J);
       for(const p of U0.filter(q=>!Hs.has(q)&&J.some(j=>edge(q,j)))){
         let q=p;while(!Hs.has(q)){keep.add(q);q=parent.get(q)}
         A(J.includes(q),"feedback hub");
       }
       const K=[...keep],t=cut(K),full=cut(U0);
       A(t.D===full.D,"feedback cost equality");
       const admissible=cuts.filter(z=>ho.every(q=>z.U.includes(q)===J.includes(q)));
       for(const z of admissible){A(z.D>=t.D,"feedback mincost");if(z.D===t.D)A(K.every(p=>z.U.includes(p)),"feedback inclusion minimum");c.feedbackMinimizerChecks++}
       const omitted=U0.filter(p=>!keep.has(p)&&keep.has(parent.get(p)));
       A(t.N%ip(omitted.map(p=>x.get(p)))===0n,"discarded root product divides numerator");
       for(const p of omitted)A(x.get(p)<2n*t.D,"discarded root cap");
       c.feedbackCutChecks++;c.discardedRootProducts++;
     }
     c.hubProfiles++;
   }
   c.knownUPNs++;
 }
 // Small arbitrary positive-absorption directed networks, NOT UPNs.
 let seed=1052;const next=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 for(let trial=0;trial<220;trial++){
   const n=2+next()%6,V=Array.from({length:n},(_,i)=>i+1),all=[0,...V],W=Array.from({length:n+1},()=>Array(n+1).fill(0));
   for(const p of V)for(const q of V)if(p!==q)W[p][q]=next()%6===0?1+next()%12:0;
   for(const p of V){let a=V.reduce((z,q)=>z+W[q][p],0),b=V.reduce((z,q)=>z+W[p][q],0);W[0][p]=Math.max(0,b-a)+1+next()%3;A(a+W[0][p]>b,"positive absorption")}
   const cuts=sets(V).map(U=>({U,D:all.filter(p=>!U.includes(p)).reduce((s,p)=>s+U.reduce((z,q)=>z+W[p][q],0),0)}));
   const cs=V.map(q=>canonical(cuts,q).U),edge=(p,q)=>W[p][q]>0;
   for(let i=0;i<n;i++){
     A(reach(cs[i],V[i],edge).size===cs[i].length&&reach(cs[i],V[i],edge,true).size===cs[i].length,"synthetic SCC");c.syntheticCanonicalCuts++;
     for(let j=i+1;j<n;j++){const U=cs[i],T=cs[j];A(!U.some(p=>T.includes(p))||U.every(p=>T.includes(p))||T.every(p=>U.includes(p)),"synthetic laminarity");c.syntheticLaminarPairs++}
   }
   c.syntheticGraphs++;
 }
 for(let D=3;D<=10001;D+=2){
   const m=(2n*B(D)-1n).toString(2).length-1,omega=[...fac(D).values()].reduce((a,b)=>a+b,0);
   A(2n**B(m+omega)<B(D)**2n,"integer bound m+Omega");
   c.integerLogBoundControls++;
 }
 return c;
}
console.log(JSON.stringify(verify()));
