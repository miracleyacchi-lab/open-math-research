function audit() {
 const ok=(v,m)=>{if(!v)throw Error(m)}, abs=x=>x<0n?-x:x, prod=a=>a.reduce((s,x)=>s*x,1n), pow=(b,e)=>BigInt(b)**BigInt(e);
 function clog(b,x){let k=0,p=1n;while(p<x){p*=BigInt(b);k++}return k}
 function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
 function factor(x){let a=[];for(let q=2n;q*q<=x;q+=(q===2n?1n:2n)){let v=0;while(x%q===0n){x/=q;v++}if(v)a.push([q,v])}if(x>1n)a.push([x,1]);return a}
 function forest(beta,n,m=null){
  const gamma=7-beta;
  let Q=pow(beta,n)+1n;
  if(m!==null){let den=pow(beta,m)+1n;ok(Q%den===0n,"quotient integrality");Q/=den}
  let fs=factor(Q),c=fs.find(([p])=>p===BigInt(gamma))?.[1]??0,rows=[],seen=new Set(),bad=false;
  function walk(p){
   if(seen.has(String(p))){bad=true;return -1}seen.add(String(p));
   let f=factor(p+1n),h=f.find(([q])=>q===BigInt(beta))?.[1]??0,w=f.find(([q])=>q===BigInt(gamma))?.[1]??0;
   let ord=f.filter(([q])=>q!==2n&&q!==5n);if(ord.some(([q,v])=>v!==1)){bad=true;return -1}
   let ch=ord.map(([q])=>walk(q));if(bad)return -1;
   rows.push({p,h,w,ch});return rows.length-1;
  }
  let roots=[];for(let [p,v] of fs)if(p!==BigInt(gamma)){if(p===BigInt(beta)||v!==1){bad=true;break}roots.push(walk(p));if(bad)break}
  if(bad)return null;
  let H=rows.reduce((s,v)=>s+v.h,0),W=c+rows.reduce((s,v)=>s+v.w,0);
  ok(pow(gamma,c)*prod(roots.map(i=>rows[i].p))===Q,"source product");
  ok(Q*prod(rows.map(v=>v.p+1n))===pow(beta,H)*pow(gamma,W)*prod(rows.map(v=>v.p)),"telescoping");
  return {beta,gamma,n,m,Q,c,rows,roots,H,W};
 }
 const counts={fullSourceInputs:0,quotientInputs:0,admissibleFull:0,admissibleQuotient:0,sourceTelescope:0,rankSystems:0,clusters:0,adjacentGapRows:0,fullRank:0,groupedSystems:0,projectionProfiles:0,projections:0,nondegenerateProfiles:0,degenerateProfiles:0,syntheticSkeletons:0,linearCoefficientChecks:0,linearCongruences:0,carryGapProfiles:0,carryGapTriggers:0,actualBalances:0,actualSourceChecks:0};
 function key(a){return a.join(",")}
 function mon(d,i=-1,c=1n){let a=Array(d).fill(0);if(i>=0)a[i]=1;return new Map([[key(a),c]])}
 function add(P,k,c){let v=(P.get(k)??0n)+c;if(v)P.set(k,v);else P.delete(k)}
 function mul(P,Q){let R=new Map();for(let [a,c] of P)for(let[b,d]of Q){let x=a.split(",").map(Number),y=b.split(",").map(Number);add(R,key(x.map((v,i)=>v+y[i])),c*d)}return R}
 function scale(P,c){let R=new Map();for(let [k,v] of P)if(v*c)R.set(k,v*c);return R}
 function norm(P){return [...P.values()].reduce((s,c)=>s+abs(c),0n)}
 function evaluate(P,x){let z=0n;for(let [k,c] of P)z+=c*prod(k.split(",").map((t,i)=>x[i]**BigInt(t)));return z}
 function rank(M,d){M=M.map(row=>row.map(BigInt));let r=0;for(let j=0;j<d;j++){let i=M.findIndex((row,i)=>i>=r&&row[j]!==0n);if(i<0)continue;[M[i],M[r]]=[M[r],M[i]];let p=M[r][j];for(let i=r+1;i<M.length;i++){let q=M[i][j];if(q===0n)continue;for(let k=j;k<d;k++)M[i][k]=p*M[i][k]-q*M[r][k];let g=M[i].reduce((s,x)=>gcd(s,x),0n);if(g>1n)M[i]=M[i].map(x=>x/g)}r++}return r}
 function rankCheck(F,groups){
  let {beta,gamma,n,m,c,rows,roots,W}=F,r=groups.length,d=r+1+(m!==null?1:0),z=key(Array(d).fill(0));
  let mark=new Map();groups.forEach((group,j)=>group.forEach(i=>{ok(!mark.has(i),"group disjoint");mark.set(i,j);ok(rows[i].h===rows[group[0]].h,"group equal")}));
  let H0=rows.reduce((s,v,i)=>s+(mark.has(i)?0:v.h),0),J=H0+clog(beta,pow(2,rows.length)*pow(gamma,W))+3;
  let fs=[];for(let i=0;i<rows.length;i++){let v=rows[i],P=mon(d);for(let j of v.ch)P=mul(P,fs[j]);P=scale(P,pow(gamma,v.w)*(mark.has(i)?1n:pow(beta,v.h)));if(mark.has(i))P=mul(P,mon(d,mark.get(i)));add(P,z,-1n);fs.push(P)}
  let P=mon(d,-1,pow(gamma,c));for(let i of roots)P=mul(P,fs[i]);
  if(m!==null){let t=mon(d,r+1);add(t,z,1n);P=mul(P,t)}
  add(P,key(Array.from({length:d},(_,j)=>j===r?1:0)),-1n);add(P,z,-1n);
  let u=[...groups.map(g=>rows[g[0]].h),n,...(m===null?[]:[m])],x=u.map(v=>pow(beta,v));
  ok(evaluate(P,x)===0n,"exact polynomial");ok(norm(P)<pow(beta,J),"coefficient norm");
  let terms=[...P].map(([k,c])=>{let alpha=k.split(",").map(Number),e=alpha.reduce((s,t,i)=>s+t*u[i],0);return {alpha,e,c}}).sort((x,y)=>x.e-y.e);
  let blocks=[];for(let t of terms){if(!blocks.length||t.e-blocks.at(-1).at(-1).e>=J)blocks.push([]);blocks.at(-1).push(t)}
  let M=[];for(let block of blocks){let base=block[0].e;ok(block.reduce((s,t)=>s+t.c*pow(beta,t.e-base),0n)===0n,"zero cluster");counts.clusters++;
   for(let j=1;j<block.length;j++){let a=block[j-1],b=block[j],v=b.alpha.map((x,i)=>x-a.alpha[i]);ok(v.reduce((s,t,i)=>s+t*u[i],0)===b.e-a.e&&b.e-a.e<J,"adjacent row");M.push(v);counts.adjacentGapRows++}
  }
  ok(rank(M,d)===d,"full rank");let sizes=prod(groups.map(g=>BigInt(g.length)));
  for(let t of u)ok(BigInt(t)**2n<=BigInt(J)**2n*BigInt(d)**BigInt(d)*sizes**2n,"Hadamard bound");
  counts.rankSystems++;counts.fullRank++;if(groups.some(g=>g.length>1))counts.groupedSystems++;
 }
 function projection(F){
  let {beta,gamma,n,m,c,rows,roots,W,H}=F;if(H>n||!rows.length)return;
  let leaves=rows.map((v,i)=>i).filter(i=>!rows[i].ch.length),L=leaves.length,K=H-leaves.reduce((s,i)=>s+rows[i].h,0),U=K+clog(beta,pow(gamma,W)),D=2*U+2;
  let order=[...leaves.map(i=>({i,e:rows[i].h})),...(m===null?[]:[{i:-1,e:m}])].sort((a,b)=>a.e-b.e),active=new Set();
  function evalPart(active){let v=[];for(let i=0;i<rows.length;i++){let x=rows[i];v.push(x.ch.length?pow(beta,x.h)*pow(gamma,x.w)*prod(x.ch.map(j=>v[j]))-1n:active.has(i)?x.p:-1n)}return pow(gamma,c)*prod(roots.map(i=>v[i]))*(m!==null&&active.has(-1)?pow(beta,m)+1n:1n)-1n}
  let initial=evalPart(active),S=0;counts.projectionProfiles++;if(initial)counts.nondegenerateProfiles++;else counts.degenerateProfiles++;
  for(let k=0;k<order.length;k++){let v=evalPart(active),e=order[k].e;ok(v%pow(beta,e)===0n,"partial congruence");ok(abs(v)<=pow(beta,D+S),"projection size");if(k||initial)ok(v!==0n&&e<=D+S,"projection nonzero/bound");active.add(order[k].i);S+=e;counts.projections++}
  ok(evalPart(active)===pow(beta,n),"final value");
  if(initial)ok(BigInt(n)<=BigInt(U+1)+(pow(2,order.length)-1n)*BigInt(D),"nondegenerate bound");
  if(m===null){let R=clog(beta,BigInt(L));ok(BigInt(n)<=pow(2,L-1)*BigInt((L+2)*U+L*R+2),"full leaf bound")}
 }
 function checks(F){counts.sourceTelescope++;let k=F.rows.length,idx=Array.from({length:k},(_,i)=>i);rankCheck(F,[]);for(let j=0;j<Math.min(k,4);j++)rankCheck(F,[[idx[j]]]);if(k){rankCheck(F,idx.slice(0,Math.min(k,5)).map(i=>[i]));let by=new Map();for(let i of idx){let h=F.rows[i].h;if(!by.has(h))by.set(h,[]);by.get(h).push(i)}rankCheck(F,[...by.values()].slice(0,4))}projection(F)}
 for(let beta of [2,5])for(let n=1;n<=(beta===2?32:12);n++){
  counts.fullSourceInputs++;let F=forest(beta,n);if(F){counts.admissibleFull++;checks(F)}
  for(let m=1;m<n;m++)if(n%m===0&&(n/m)%2===1){counts.quotientInputs++;let Q=forest(beta,n,m);if(Q){counts.admissibleQuotient++;checks(Q)}}
 }
 let actual=[];for(let[a,e]of [[2,1],[6,1],[18,4]]){let B=forest(2,a),F=forest(5,e);ok(B&&F,"known forests");let rows=[...B.rows,...F.rows];ok(new Set(rows.map(v=>String(v.p))).size===rows.length,"disjoint E");ok((pow(2,a)+1n)*(pow(5,e)+1n)*prod(rows.map(v=>v.p+1n))===pow(2,a+1)*pow(5,e)*prod(rows.map(v=>v.p)),"known E");counts.actualBalances++;for(let Q of[B,F]){checks(Q);counts.actualSourceChecks++}actual.push({a,e,L2:B.rows.filter(v=>!v.ch.length).length,L5:F.rows.filter(v=>!v.ch.length).length,H2:B.H,H5:F.H,W2:B.W,W5:F.W})}
 let seed=20261208n;function rnd(n){seed=(1664525n*seed+1013904223n)%pow(2,32);return Number(seed%BigInt(n))}
 // Degenerate constant +1 skeletons: even groups of leaves followed by unit nodes.
 for(let t=0;t<800;t++){
  let beta=t%2?2:5,gamma=7-beta,L=2*(1+rnd(4)),rows=[],roots=Array.from({length:L},(_,i)=>i);
  for(let i=0;i<L;i++){let h=beta===2?2+rnd(8):rnd(6),w=beta===2?rnd(4):2+rnd(3);rows.push({h,w,ch:[]})}
  while(roots.length>1){let a=roots.splice(0,2);rows.push({h:beta===2?1:0,w:beta===2?0:1,ch:a});roots.unshift(rows.length-1);if(roots.length>1&&rnd(2)===1){ // keep the remaining immediate leaf count even by building a separate pair
     let j=roots.findIndex(x=>x<L);if(j>=0&&j+1<roots.length&&roots[j+1]<L){let b=roots.splice(j,2);rows.push({h:beta===2?1:0,w:beta===2?0:1,ch:b});roots.push(rows.length-1)}
   }}
  // The chosen binary grouping may have an odd immediate leaf count; retain only genuine +1 constant skeletons.
  let z=rows.map((v,i)=>v.ch.length?2n*prod(v.ch.map(j=>0n))-1n:-1n); // recompute below using child constants
  for(let i=0;i<rows.length;i++)z[i]=rows[i].ch.length?2n*prod(rows[i].ch.map(j=>z[j]))-1n:-1n;
  if(prod(roots.map(i=>z[i]))!==1n)continue;
  let parents=Array(rows.length).fill(-1);for(let i=L;i<rows.length;i++)for(let j of rows[i].ch)parents[j]=i;
  let d=Array.from({length:L},(_,i)=>{let v=i,k=0;while(parents[v]>=0){v=parents[v];k++}return k});
  function evalX(x){let v=[];for(let i=0;i<rows.length;i++)v.push(i<L?x[i]-1n:2n*prod(rows[i].ch.map(j=>v[j]))-1n);return prod(roots.map(i=>v[i]))}
  for(let i=0;i<L;i++){let x=Array(L).fill(0n);x[i]=2n;ok(evalX(x)-1n===-2n*pow(2,d[i]),"linear coefficient");counts.linearCoefficientChecks++}
  let m=Math.min(...rows.slice(0,L).map(v=>v.h)),x=rows.slice(0,L).map(v=>pow(beta,v.h)*pow(gamma,v.w)),lin=x.reduce((s,v,i)=>s+pow(2,d[i])*v,0n);
  ok((evalX(x)-1n+lin)%pow(beta,2*m)===0n,"linear congruence");counts.linearCongruences++;counts.syntheticSkeletons++;
 }
 // Test the positive linear-sum gap lemma independently of any prime labels.
 for(let t=0;t<12000;t++){let beta=t%2?2:5,L=2+rnd(12),m=rnd(14),s=[m,...Array.from({length:L-1},()=>m+rnd(25))].sort((a,b)=>a-b),c=s.map(()=>BigInt(1+rnd(250)));
  if(t%4===0&&m<=5){let modulus=pow(beta,m),k=s.reduce((v,x,i)=>v+c[i]*pow(beta,x-m),0n);c[0]+=(modulus-k%modulus)%modulus}
  let R=clog(beta,c.reduce((s,x)=>s+x,0n)),T=s.reduce((z,h,i)=>z+c[i]*pow(beta,h),0n);counts.carryGapProfiles++;if(T%pow(beta,2*m)===0n){ok(m<=L*R,"positive gap lemma");counts.carryGapTriggers++}
 }
 return {counts,actual,scope:"Local admissible plus-power sources and quotients need not extend to full E. Synthetic skeletons and positive coefficient profiles are arithmetic regressions, not prime-forest or H2 witnesses. All actual E controls are outside H2. No finite test proves a universal theorem."};
}
console.log(JSON.stringify(audit(),null,2));
