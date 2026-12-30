// Arithmetic-only checker. Call check(data) on the literal JSON.
// Every accepted row is consumed by the symbolic physical relay + lower theorems.
function check(data) {
 const fail=(s,z)=>{throw Error(s+' '+JSON.stringify(z))}, set=a=>new Set(a);
 function norm(C) {
  let Ms=new Set(); function parts(p,s,n,m){if(s===0){if(n>=2)Ms.add(m);return}for(let i=p;i<=s;i++)parts(i,s-i,n+1,m*(i+1))}
  parts(1,C+1,0,1);let out=[];
  for(let M of Ms)for(let P=C+1;P<=M/2;P++){let Q=M-P,lam=Math.ceil(C*P*Q/M)-1,D=C*P*Q-lam*M;if(D<C)out.push([C,M,P,Q,lam,D].join(':'))}
  return out.sort();
 }
 function key(z){return [z.C,z.M,z.P,z.Q,z.lam,z.D].join(':')}
 let keys=data.records.concat(data.uncovered).map(key).sort(), target=norm(7).concat(norm(8)).sort();
 if(keys.join('|')!==target.join('|'))fail('incorrect normalized partition',keys);
 function checkRelay(a,D,maxF,maxD,maxP){
  if(a.length<1||a[0].d!==0)fail('center',a);
  for(let j=0;j<a.length;j++){
   let {d,f}=a[j];if(d<0||d>maxD||f<0||f>Math.min(maxF,D-1+d,maxP)|| (j>0&&d>1+a[j-1].f))fail('relay gate',a)
  }return a[a.length-1].f
 }
 let n=0,byC={}, out=[];
 for(let z of data.records){
  let {C,M,P,Q,lam,D,u,v,H,L,Rr,Rc,rowPairsBase,rowPairsPlus,colPairsBase,colPairsPlus,dA,dB,leftCenterOut,leftCenterOut:lft,rightCenterOut:rgt,k,tmin,lower}=z,A=P-1,B=Q-1;
  if(P+Q!==M||lam!==Math.ceil(C*P*Q/M)-1||D!==C*P*Q-lam*M||D<=0||D>=C||u+v!==C-1||H!==lam-u*Q||L!==lam-v*P||H<=0||H>=Q||L<=0||L>=P)fail('critical baseline',z);
  let mk=(N,b,p)=>{if(b<0||p<0||p>=N)fail('pairs profile',z);return Array.from({length:N},(_,i)=>b+(i<p?1:0))};
  let rp=mk(A,rowPairsBase,rowPairsPlus),cp=mk(B,colPairsBase,colPairsPlus),sum=x=>x.reduce((s,n)=>s+n,0);
  let rH=rp.map(x=>C-1-2*x),cH=cp.map(x=>C-1-2*x),cA=Math.min(...cH),mA=Math.max(...cH),cB=Math.min(...rH),mB=Math.max(...rH);
  if(rH.concat(cH).some(x=>x<0)||rp.some(x=>x>v)||cp.some(x=>x>u)||2*sum(rp)!==Rr||2*sum(cp)!==Rc||Rr+Rc!==2*lam)fail('private even capacity',z);
  let KA=L+v-1-mA, KB=H+u-1-mB;
  if(KA<dA||KB<dB||KA+mA-cA>A||KB+mB-cB>B||dA>=L||dB>=H||dA<0||dB<0)fail('endpoint extra gates',z);
  let TA=H*A+KA*Q,TB=L*B+KB*P;
  for(let j=cA+1;j<=mA;j++){let rem=Q-cH.filter(h=>h>=j).length;if(rem<2)fail('A partial rows',z);TA+=rem}
  for(let j=cB+1;j<=mB;j++){let rem=P-rH.filter(h=>h>=j).length;if(rem<2)fail('B partial cols',z);TB+=rem}
  if(dA!==Math.max(0,TA-Q*A)||dB!==Math.max(0,TB-P*B))fail('slab repair counts',z);
  let fA=checkRelay(lft,D,u,L,Q-H-1),fB=checkRelay(rgt,D,v,H,P-L-1);
  if(cA+1+dA+u-fA>C||cB+1+dB+v-fB>C||k!==2+lft.length+rgt.length||tmin!==k*lam||k*D<=C)fail('boundary or threshold',z);
  // Construct actual cyclic LL offset ownership. Put offset 0 on col side, in its FREE set.
  let ro=[],co=[],rNext=1,cNext=1+sum(rp);
  for(let a of rp){ro.push(Array.from({length:a},()=>rNext++))}
  let zero=false;for(let a of cp){let x=[];for(let i=0;i<a;i++){if(!zero){x.push(0);zero=true}else x.push(cNext++)}co.push(x)}
  if(!zero||cNext!==lam||set(ro.concat(co).flat()).size!==lam)fail('LL partition',z);
  function assign(owned,quota,freeN,del,mixedMax){
   let lists=owned.map(x=>x.filter(i=>i!==0)),reserved=set([0,...lists.flat()]),free=[0],bridge=[];
   let unused=Array.from({length:lam-1},(_,i)=>i+1).filter(i=>!reserved.has(i));
   for(let list of lists){while(list.length<quota){if(!unused.length)fail('normal private filler',z);list.push(unused.shift())}}
   while(bridge.length<quota){if(!unused.length)fail('bridge filler',z);bridge.push(unused.shift())}
   while(free.length<freeN){if(!unused.length)fail('free filler',z);free.push(unused.shift())}
   if(unused.length||set(lists.flat().concat(bridge,free)).size!==lam)fail('offset partition',z);
   for(let i=0;i<owned.length;i++)if(owned[i].some(w=>!lists[i].includes(w)&&!free.includes(w)))fail('actual LL slot availability',z);
   let deleted=free.slice(1,1+del), mixed=bridge.concat(free).filter(x=>x!==0&&!deleted.includes(x)).slice(0,mixedMax);
   if(deleted.length!==del||mixed.length!==mixedMax)fail('actual endpoint offset availability',z);
   return {lists,bridge,free,deleted,mixed};
  }
  let aa=assign(ro,v,L,dA,mA),bb=assign(co,u,H,dB,mB);
  // Normal private groups are endpoint baseline labels exactly. Mixed groups and deleted groups disjoint and avoid normal private.
  if(aa.lists.length*v!==v*A||bb.lists.length*u!==u*B||aa.deleted.some(x=>aa.mixed.includes(x))||bb.deleted.some(x=>bb.mixed.includes(x)))fail('normal alignment',z);
  let [hr,hc,w]=lower,l=lam+1,dd=D-M,X=(l-1)*(A+B)-C*A*B;
  if(hr<0||hc<0||hr>Math.min(C-1,l-1)||hc>Math.min(C-1,l-1)||w!==hr*A+hc*B||w<X+dd-C||w>X)fail('lower actual signed window',z);
  n++;byC[C]=(byC[C]||0)+1;out.push({key:key(z),chainBlocks:k,tmin,verified:true})
 }
 return {ok:true,enumerated:keys.length,certified:n,uncovered:data.uncovered.length,byC,records:out};
}
