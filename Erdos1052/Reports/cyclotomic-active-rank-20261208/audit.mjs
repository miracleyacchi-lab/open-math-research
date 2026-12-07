function audit(){
 const ok=(v,m)=>{if(!v)throw Error(m)},abs=x=>x<0n?-x:x,pow=(b,e)=>BigInt(b)**BigInt(e),prod=xs=>xs.reduce((z,x)=>z*x,1n);
 function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}
 function ceilLog(b,x){let k=0,p=1n;while(p<x){p*=BigInt(b);k++}return k}
 function factor(x){let a=[];for(let q=2n;q*q<=x;q+=(q===2n?1n:2n)){let v=0;while(x%q===0n){x/=q;v++}if(v)a.push([q,v])}if(x>1n)a.push([x,1]);return a}
 function modpow(b,e,m){let x=BigInt(b)%m,y=1n;for(let n=BigInt(e);n;n>>=1n,x=x*x%m)if(n&1n)y=y*x%m;return y}
 function divisors(n){let a=[];for(let d=1;d<=n;d++)if(n%d===0)a.push(d);return a}
 const counts={hostInputs:0,hostAdmissible:0,packetInputs:0,packetAdmissible:0,mobiusIdentities:0,packetProductChecks:0,primitiveOrders:0,groupedPackets:0,rankSystems:0,allActive:0,selective:0,commonScale:0,groupedMarks:0,zeroClusters:0,adjacentRows:0,fullRank:0,heightBounds:0,binomialProfiles:0,nontrivialBinomialProfiles:0,binomialWitnesses:0,exactE:0,actualPackets:0};
 function signed(n){let u=n;while(u%2===0)u/=2;let primes=factor(BigInt(u)).map(([p])=>Number(p)),R=primes.reduce((x,y)=>x*y,1),m=n/R,A=[];
 for(let mask=0;mask<(1<<primes.length);mask++){let d=1,k=0;for(let i=0;i<primes.length;i++)if(mask&(1<<i)){d*=primes[i];k++}A.push({e:n/d,v:k%2?-1:1})}
 return {A:A.sort((x,y)=>x.e-y.e),R,m};}
 function ratio(beta,A){let U=1n,D=1n;for(let {e,v} of A){let a=pow(beta,e)+1n;if(v>0)U*=a**BigInt(v);else D*=a**BigInt(-v)}ok(U%D===0n,"integer ratio");return U/D}
 function closure(beta,Q){
  let gamma=7-beta,fs=factor(Q),rows=[],seen=new Set(),bad=false,roots=[],c=fs.find(([p])=>p===BigInt(gamma))?.[1]??0;
  function walk(p){if(seen.has(String(p))){bad=true;return -1}seen.add(String(p));let f=factor(p+1n),h=f.find(([q])=>q===BigInt(beta))?.[1]??0,w=f.find(([q])=>q===BigInt(gamma))?.[1]??0,ordinary=f.filter(([q])=>q!==2n&&q!==5n);if(ordinary.some(([q,v])=>v!==1)){bad=true;return -1}let ch=ordinary.map(([q])=>walk(q));if(bad)return -1;rows.push({p,h,w,ch});return rows.length-1;}
  for(let [p,v] of fs){if(p===BigInt(gamma))continue;if(p===BigInt(beta)||v!==1)return null;roots.push(walk(p));if(bad)return null}
  let H=rows.reduce((s,r)=>s+r.h,0),W=c+rows.reduce((s,r)=>s+r.w,0);
  ok(pow(gamma,c)*prod(roots.map(i=>rows[i].p))===Q,"source product");ok(Q*prod(rows.map(r=>r.p+1n))===pow(beta,H)*pow(gamma,W)*prod(rows.map(r=>r.p)),"telescope");return {beta,gamma,Q,rows,roots,c,H,W}
 }
 function key(v){return v.join(",")}
 function mon(d,c=1n,i=-1,e=1){let x=Array(d).fill(0);if(i>=0)x[i]=e;return new Map([[key(x),c]])}
 function add(P,k,c){let q=(P.get(k)??0n)+c;if(q)P.set(k,q);else P.delete(k)}
 function scale(P,c){return new Map([...P].map(([k,v])=>[k,v*c]).filter(([k,v])=>v!==0n))}
 function mul(P,Q){let z=new Map();for(let[k,c]of P)for(let[l,d]of Q){let a=k.split(",").map(Number),b=l.split(",").map(Number);add(z,key(a.map((x,i)=>x+b[i])),c*d)}return z}
 const norm=P=>[...P.values()].reduce((s,x)=>s+abs(x),0n);
 function evalP(P,vals){return [...P].reduce((z,[k,c])=>z+c*prod(k.split(",").map((e,i)=>vals[i]**BigInt(e))),0n)}
 function rank(A,d){A=A.map(x=>x.map(BigInt));let r=0;for(let j=0;j<d;j++){let i=A.findIndex((x,k)=>k>=r&&x[j]!==0n);if(i<0)continue;[A[i],A[r]]=[A[r],A[i]];let p=A[r][j];for(let i=r+1;i<A.length;i++){let q=A[i][j];if(!q)continue;for(let k=j;k<d;k++)A[i][k]=p*A[i][k]-q*A[r][k];let g=A[i].reduce((s,x)=>gcd(s,x),0n);if(g>1n)A[i]=A[i].map(x=>x/g)}r++}return r}
 function rankCheck(F,A,groups,active,base=null){
  const {beta,gamma,rows,roots,c,W}=F,r=groups.length,common=base!==null,d=r+(common?1:active.length),z=key(Array(d).fill(0));
  ok(d>=1,"positive dimension");
  const rowGroup=new Map();groups.forEach((g,j)=>g.forEach(i=>{ok(!rowGroup.has(i),"disjoint marks");rowGroup.set(i,j);ok(rows[i].h===rows[g[0]].h,"shared heights")}));
  let aindex=new Map(active.map((e,i)=>[e,r+i])),H0=rows.reduce((s,x,i)=>s+(rowGroup.has(i)?0:x.h),0),M=A.reduce((s,x)=>s+Math.abs(x.v),0),frozen=common?0:A.reduce((s,x)=>s+(aindex.has(x.e)?0:Math.abs(x.v)*x.e),0),J=H0+frozen+ceilLog(beta,pow(2,rows.length+M)*pow(gamma,W))+2;
  let fp=[];for(let i=0;i<rows.length;i++){let x=rows[i],p=mon(d,pow(gamma,x.w));if(rowGroup.has(i))p=mul(p,mon(d,1n,rowGroup.get(i)));else p=scale(p,pow(beta,x.h));for(let j of x.ch)p=mul(p,fp[j]);add(p,z,-1n);fp.push(p)}
  let L=mon(d,pow(gamma,c)),R=mon(d);for(let j of roots)L=mul(L,fp[j]);
  for(let {e,v} of A){let p;if(common){ok(e%base===0,"common scale");p=mon(d,1n,r,e/base);add(p,z,1n)}else if(aindex.has(e)){p=mon(d,1n,aindex.get(e));add(p,z,1n)}else p=mon(d,pow(beta,e)+1n);for(let j=0;j<Math.abs(v);j++){if(v<0)L=mul(L,p);else R=mul(R,p)}}
  let P=L;for(let[k,c]of R)add(P,k,-c);let u=[...groups.map(g=>rows[g[0]].h),...(common?[base]:active)];ok(evalP(P,u.map(e=>pow(beta,e)))===0n,"exact equation");ok(norm(P)<pow(beta,J),"norm bound");
  let terms=[...P].map(([k,c])=>{let a=k.split(",").map(Number);return {a,c,e:a.reduce((s,x,j)=>s+x*u[j],0)}}).sort((x,y)=>x.e-y.e),clusters=[];
  for(let t of terms){if(!clusters.length||t.e-clusters.at(-1).at(-1).e>=J)clusters.push([]);clusters.at(-1).push(t)}
  let mat=[];for(let B of clusters){let e0=B[0].e;ok(B.reduce((s,t)=>s+t.c*pow(beta,t.e-e0),0n)===0n,"zero cluster");counts.zeroClusters++;for(let i=1;i<B.length;i++){let row=B[i].a.map((x,j)=>x-B[i-1].a[j]);ok(row.reduce((s,x,j)=>s+x*u[j],0)===B[i].e-B[i-1].e&&B[i].e-B[i-1].e<J,"adjacent gap");mat.push(row);counts.adjacentRows++}}
  ok(rank(mat,d)===d,"rank");counts.fullRank++;
  let G=prod(groups.map(g=>BigInt(g.length))),K=common?G:G*prod(active.map(e=>BigInt(Math.abs(A.find(x=>x.e===e).v))));let targets=common?[base]:u;
  for(let t of targets){ok(BigInt(t)**2n<=BigInt(d)**BigInt(d)*BigInt(J)**2n*K**2n,"Hadamard");counts.heightBounds++}
  if(beta===2){let Jb=2*H0+groups.reduce((s,g)=>s+g.length,0)+M+ceilLog(2,pow(5,W))+2+frozen;ok(J<=Jb,"binary bound")}
  counts.rankSystems++;if(common)counts.commonScale++;else if(active.length===A.length)counts.allActive++;else counts.selective++;if(groups.some(g=>g.length>1))counts.groupedMarks++;
 }
 function testPacket(F,A,base){
  const all=A.map(x=>x.e).sort((a,b)=>b-a),ids=F.rows.map((x,i)=>i).sort((i,j)=>F.rows[j].h-F.rows[i].h),gsets=[[],...ids.slice(0,Math.min(ids.length,3)).map(i=>[[i]])];if(ids.length>=2)gsets.push(ids.slice(0,2).map(i=>[i]));let groups=new Map();for(let i of ids){let h=F.rows[i].h;if(!groups.has(h))groups.set(h,[]);groups.get(h).push(i)}let g=[...groups.values()].slice(0,2);if(g.some(x=>x.length>1))gsets.push(g);
  let choices=[all,[all[0]]];if(all.length>2)choices.push(all.slice(0,2));choices=choices.filter((x,i)=>!choices.slice(0,i).some(y=>key(y)===key(x)));
  for(let gs of gsets){for(let T of choices)rankCheck(F,A,gs,T);if(base!==null)rankCheck(F,A,gs,[],base)}
 }
 function combine(A,B){let m=new Map();for(let x of [...A,...B])m.set(x.e,(m.get(x.e)??0)+x.v);return [...m].filter(([e,v])=>v!==0).map(([e,v])=>({e,v}))}
 function orderHalf(beta,p,n){ok(modpow(beta,n,p)===p-1n,"plus root");for(let[q,v] of factor(BigInt(2*n)))ok(modpow(beta,BigInt(2*n)/q,p)!==1n,"primitive order");counts.primitiveOrders++}
 let known=[];
 for(let beta of [2,5])for(let n=1;n<=(beta===2?32:12);n++){
  counts.hostInputs++;let host=closure(beta,pow(beta,n)+1n);if(host)counts.hostAdmissible++;
  let b=n;while(b%2===0)b/=2;let ds=divisors(b).map(d=>d*n/b),packets=[],hostProduct=1n;
  for(let e of ds){let {A,R,m}=signed(e),Q=ratio(beta,A);counts.mobiusIdentities++;counts.packetInputs++;hostProduct*=Q;let F=closure(beta,Q);packets.push({e,A,Q,F,m});
    if(F){counts.packetAdmissible++;testPacket(F,A,m);if(host)for(let i of F.roots)orderHalf(beta,F.rows[i].p,e)}
  }
  ok(hostProduct===pow(beta,n)+1n,"cyclotomic factorization");counts.packetProductChecks++;
  if(host&&packets.length>=2){for(let i=0;i<packets.length;i++)for(let j=i+1;j<packets.length;j++){let a=packets[i],b=packets[j],A=combine(a.A,b.A),Q=a.Q*b.Q,F=closure(beta,Q);ok(F&&ratio(beta,A)===Q,"combined packet");counts.groupedPackets++;testPacket(F,A,null)}}
 }
 for(let [a,e] of [[2,1],[6,1],[18,4]]){let B=closure(2,pow(2,a)+1n),C=closure(5,pow(5,e)+1n),P=[...B.rows,...C.rows];ok(new Set(P.map(v=>String(v.p))).size===P.length,"disjoint E");ok((pow(2,a)+1n)*(pow(5,e)+1n)*prod(P.map(v=>v.p+1n))===pow(2,a+1)*pow(5,e)*prod(P.map(v=>v.p)),"E");counts.exactE++;let info=[];
  for(let [beta,n]of [[2,a],[5,e]]){let u=n;while(u%2===0)u/=2;for(let d of divisors(u)){let e=d*n/u,{A,m}=signed(e),Q=ratio(beta,A),F=closure(beta,Q);ok(F,"actual packet");for(let i of F.roots)orderHalf(beta,F.rows[i].p,e);testPacket(F,A,m);counts.actualPackets++;info.push({beta,n:e,rootCount:F.roots.length,vertices:F.rows.length})}}known.push({a,e,packets:info})}
 // Source-only rigidity: independent exact Laurent products with disjoint exponent sets.
 let seed=20261208n;const rand=n=>{seed=(seed*1103515245n+12345n)%2147483647n;return Number(seed%BigInt(n))};
 function laMul(P,Q){let T=new Map();for(let[i,c]of P)for(let[j,d]of Q)T.set(i+j,(T.get(i+j)??0n)+c*d);return T}
 for(let t=0;t<9000;t++){let beta=t%2?2:5,N=1+rand(6),A=Array.from({length:N},(_,i)=>({e:i+1,v:(rand(2)?1:-1)*(1+rand(3)),s:rand(13)-6})),L=new Map([[0,1n]]),R=new Map([[0,1n]]);
  for(let x of A){let f=new Map([[0,1n]]);f.set(x.s,(f.get(x.s)??0n)+pow(beta,x.e));for(let j=0;j<Math.abs(x.v);j++)if(x.v<0)L=laMul(L,f);else R=laMul(R,f)}
  function normalized(P){let e=Math.min(...P.keys());return new Map([...P].map(([i,c])=>[i-e,c]))}
  L=normalized(L);R=normalized(R);let same=L.size===R.size&&[...L].every(([i,c])=>R.has(i)&&c*R.get(0)===R.get(i)*L.get(0));
  let act=A.filter(x=>x.s!==0);ok(same===(act.length===0),"Laurent rigidity");counts.binomialProfiles++;
  if(act.length){counts.nontrivialBinomialProfiles++;let u=act.reduce((p,q)=>Math.abs(q.s)>Math.abs(p.s)?q:p);let opp=act.filter(x=>Math.sign(x.v)!==Math.sign(u.v)&&x.e*u.s===u.e*x.s&&Math.abs(x.s)%Math.abs(u.s)===0&&Math.abs(x.s)/Math.abs(u.s)%2===1);ok(!opp.length,"max slope root witness");counts.binomialWitnesses++}
 }
 return {counts,known,scope:"Local admissibility need not imply an actual full E. Synthetic Laurent products test algebra, not H2 existence. Known E controls outside H2. Counts overlap. Finite arithmetic regressions do not prove universal theorem."}
}
console.log(JSON.stringify(audit(),null,2));
