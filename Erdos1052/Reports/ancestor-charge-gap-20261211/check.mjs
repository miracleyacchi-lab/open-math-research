function replay(){
 const P=(a)=>a.reduce((x,y)=>x*y,1n), V=(x,p)=>{let e=0;while(x%p===0n){x/=p;e++}return e},F=(n)=>{const f=new Map();for(let p=2n;p*p<=n;p=p===2n?3n:p+2n){let e=0;while(n%p===0n){n/=p;e++}if(e)f.set(p,e)}if(n>1n)f.set(n,1);return f}, check=(b)=>{if(!b)throw Error("regression assertion")};
 function* sets(xs){for(let m=1;m<2**xs.length;m++)yield xs.filter((_,i)=>m>>i&1)}
 const c={actual_hosts:0,profiles:0,group_marks:0,odd_single_marks:0,top_prefix:0,local_forests:0,local_multimarks:0};
 function inspect(L,parent,hub,J,local=false){
  const eligible=[],paths=new Map();
  for(const [v,x] of L){if(hub.has(v))continue;let z=v,path=[];while(!hub.has(z)){path.push(z);z=parent.get(z)}if(J.includes(z)&&J.some(s=>(x+1n)%s===0n)){eligible.push(v);paths.set(v,path)}}
  const N=P(J.map(s=>L.get(s))),P0=P(J.map(s=>L.get(s)+1n)),Qv=v=>P(J.map(s=>s**BigInt(V(L.get(v)+1n,s))));
  for(const mark of sets(eligible)){
   const A=[...new Set(mark.flatMap(v=>paths.get(v)))],M=mark.filter(v=>!mark.some(z=>z!==v&&paths.get(z).slice(1).includes(v)));
   const Q=P(A.map(Qv));if(N%Q!==0n)continue;
   const u=P(A.map(v=>L.get(v)+1n)),d=P(A.map(v=>L.get(v))),Z=P0*u;
   check(Z%(d*Q)===0n&&Z>=(N+Q)*d);
   const den=P0*P(M.map(v=>L.get(v)+1n)),num=J.reduce((a,s)=>a+den/(L.get(s)+1n),0n)+M.reduce((a,v)=>a+2n*den/(L.get(v)+1n),0n);
   check((Z-N*d)*(N+Q)>=Q*Z&&(Z-N*d)*den<=Z*num);
   c.group_marks++;
   if(J.length===1&&J[0]!==2n){
    const b=J[0],D=P(M.map(Qv)),U=M.reduce((a,v)=>a+D/Qv(v),0n);
    check((Q-1n)*D<(N+Q)*U);
    const min=M.map(Qv).reduce((a,b)=>a<b?a:b);
    check(min<3n*BigInt(M.length)*(N/Q));
    c.odd_single_marks++;if(local&&mark.length>1)c.local_multimarks++;
   }
  }
  if(J.length===1&&J[0]!==2n){const b=J[0],e=V(N,b),w=eligible.map(v=>V(L.get(v)+1n,b)).sort((a,b)=>b-a);
   if(w.reduce((a,b)=>a+b,0)<=e){let r=e;for(let i=1;i<=w.length;i++){r-=w[i-1];check(b**BigInt(w[i-1])<3n*BigInt(i)*b**BigInt(r));if(b===5n&&(i<=2||e>=41&&i<=4))check(2**i*r>=e);c.top_prefix++}}
  }
 }
 for(const n of [6n,60n,90n,87360n,146361946186458562560000n]){
  const f=F(n),L=new Map([...f].map(([p,e])=>[p,p**BigInt(e)])),S=new Map([...L.keys()].map(q=>[q,[...L.keys()].filter(p=>(L.get(p)+1n)%q===0n)]));check(P([...L.values()].map(x=>x+1n))===2n*n);
  const base=new Set([2n,...[...L.keys()].filter(q=>S.get(q).length>1)]);
  for(const extra of [null,...[...L.keys()].filter(q=>!base.has(q))]){
   const hub=new Set([...base,...(extra===null?[]:[extra])]),parent=new Map([...L.keys()].filter(q=>!hub.has(q)).map(q=>[q,S.get(q)[0]]));c.profiles++;
   for(const J of sets([...hub]))inspect(L,parent,hub,J);
  }
  c.actual_hosts++;
 }
 for(const b of [3n,5n,7n])for(let e=1;e<=12;e++){
  const L=new Map([[b,b**BigInt(e)]]),parent=new Map(),todo=[b];let ok=true;
  while(todo.length&&ok){const p=todo.pop();for(const [q,f] of F(L.get(p)+1n)){if(q===2n||q===b)continue;if(L.has(q)){ok=false;break}L.set(q,q**BigInt(f));parent.set(q,p);todo.push(q)}}
  if(!ok||L.size>17||[...L].filter(([p])=>p!==b).reduce((a,[p,x])=>a+V(x+1n,b),0)>e)continue;
  c.local_forests++;inspect(L,parent,new Set([b]),[b],true)
 }
 const profile=[0,0,0,0];
 for(let e=41;e<=50;e++){
  const A=Array.from({length:e+1},(_,i)=>5n**BigInt(i));
  function go(k,last,S,M,T){if(k===4)return;for(let w=1;w<=Math.min(last,e-S);w++){let s=S+w,t=T+A[M-w];if(t*(A[e]+A[s])<=(A[s]-1n)*A[M])continue;check(2**(k+1)*(e-s)>=e);profile[k]++;go(k+1,w,s,M,t)}}
  for(let w=1;w<=Math.floor(e/2);w++){if(A[e]+A[w]<=(A[w]-1n)*A[w])continue;check(2*(e-w)>=e);profile[0]++;go(1,w,w,w,1n)}
 }
 return {counts:c,synthetic_profiles:profile}
}
const a=JSON.stringify(replay()),b=JSON.stringify(replay());if(a!==b)throw Error('nondeterministic');console.log(a);
