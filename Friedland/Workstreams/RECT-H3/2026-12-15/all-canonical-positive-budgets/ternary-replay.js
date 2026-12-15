"use strict";
function audit(){
 const range=n=>Array.from({length:n},(_,j)=>j);
 const assert=(x,msg)=>{if(!x)throw Error(msg);};
 const pairs=items=>range(Math.ceil(items.length/2)).map(j=>items.slice(2*j,2*j+2));
 function match(keys, pool, ok){
  const back=new Map();
  function rec(i,seen){
   for(const j of pool)if(!seen.has(j)&&ok(i,j)){
    seen.add(j);if(!back.has(j)||rec(back.get(j),seen)){back.set(j,i);return true;}
   }
   return false;
  }
  for(const k of keys)assert(rec(k,new Set()),"Hall failure "+ JSON.stringify({keys,pool,k}));
  return new Map([...back].map(([j,i])=>[i,j]));
 }
 function run(a,b,c,d){
  const L=a+b-2,E=3*(L-2)+d,r=a*b-E,n=3*c-r,u=Math.floor(n/2),eta=n%2,m=u+eta,v=c-m,sigma=r*L-c*E;
  const sizes=range(c).map(i=>i<u?1:i<m?2:3),Ds=sizes.map(s=>E-s*(L-s+1));
  const triples=range(v).map(i=>i+m), small=range(m), leadOf=i=>i===m?c-1:i-1;
  const ordinal=range(c).map(()=>new Set());const dir=range(c).map(()=>0), bridged=[], used=new Set();
  function add(g,w,to,bridge=false){
   assert(w>=1&&w<sizes[g]&&!used.has(g+":"+w)&&!to.includes(g),"donor reuse/self "+JSON.stringify({a,b,c,d,g,w,to,used:[...used]}));
   used.add(g+":"+w);
   if(bridge){
    assert(to.length===2&&to[0]!==to[1],"pair");
    bridged.push([g,...to]);for(const s of to)dir[s]+=w;
   } else {assert(to.length===1,"ordinary");dir[to[0]]+=2*w;ordinal[to[0]].add(g);}
  }
  function slot(g,ts,w){add(g,w,ts,ts.length===2);}
  function whole(g,ts){slot(g,ts,1);slot(g,ts,2);}
  function assign(slots,pool,extra=()=>true) {
   return match(range(slots.length),pool,(i,j)=>!slots[i].includes(j)&&extra(slots[i],j));
  }
  const mix=m>1||d===3&&eta===0||d===5;
  const odd=small.filter(s=>mix&&Ds[s]%2),O=(d%2?odd.length:0);
  const H=triples.slice(0,O),S=[];
  if(d%2)for(let i=0;i<O;i++){
    S.push(triples.find(g=>!H.includes(g)&&!S.includes(g)&&(d!==5||g!==leadOf(H[i]))));
    slot(S[i],[odd[i],H[i]],1);
  }
  const remaining=triples.slice(O);
  const sparePool=triples.filter(g=>!H.includes(g)&&!S.includes(g));
  const cyclicNext=i=>(i+1)%m;
  if(d===1){
   for(let i=0;i<O;i++)for(const g of [H[i],S[i]])add(g,2,[cyclicNext(odd[i])]);
   const slots=pairs(remaining);
   for(let i=0;i<O;i++)slot(H[i],slots.shift(),1);
   for(const [i,j] of assign(slots,sparePool))slot(j,slots[i],1);
  } else if(d===2) {
   const slots=pairs(remaining), lone=slots.at(-1).length===1?slots.pop():null;
   if(lone)slot(triples.find(g=>!lone.includes(g)),lone,1);
   for(const [i,j] of assign(slots,sparePool))slot(j,slots[i],2);
  } else if(d===3) {
   if(O>=2)for(let i=0;i<O;i++){
    add(H[(i+1)%O],1,[H[i]]);
    for(const g of [H[i],S[i]])add(g,2,[cyclicNext(odd[i])]);
   }
   if(O===1){
    const W=sparePool.shift();add(W,1,H);
    if(m===1) {
      const T=sparePool.shift(), spr=remaining.filter(j=>j!==S[0]&&j!==T).slice(0,2);
      assert(spr.length===2,"split slot");
      for(const j of spr)remaining.splice(remaining.indexOf(j),1);
      slot(S[0],spr,2);slot(T,spr,1);
    } else add(S[0],2,[cyclicNext(odd[0])]);
    whole(H[0],remaining.splice(0,2));
   }
   const slots=pairs(remaining);
   for(const [i,j] of assign(slots,sparePool)) {
    if(slots[i].length===2)whole(j,slots[i]);else slot(j,slots[i],2);
   }
  } else {
   for(const i of triples)add(leadOf(i),2,[i]);
   if(d===5){
    const lone=remaining.length%2?remaining.pop():null, hf=remaining.length/2, A=remaining.slice(0,hf), B=remaining.slice(hf);
    const slots=[...match(A,B,(i,j)=>j!==leadOf(i)&&i!==leadOf(j))].map(([i,j])=>[i,j]);
    if(lone!==null)slots.push([lone]);
    if(m===1&&eta)slot(u,slots.shift(),1);
    const okay=(ts,g)=>ts.every(j=>g!==j&&g!==leadOf(j));
    const forced=match(H,range(slots.length),(g,i)=>okay(slots[i],g));
    for(const [g,i] of forced)slot(g,slots[i],1);
    const occupied=new Set(forced.values()),left=slots.filter((_,i)=>!occupied.has(i));
    for(const [i,j] of assign(left,sparePool,okay))slot(j,left[i],1);
   }
  }
  if(eta&&u)add(u,1,[0]);
  const bins=small.map(i=>Math.max(0,Math.ceil((Ds[i]-dir[i])/2)));
  const ones=triples.filter(i=>!used.has(i+":1")),twos=triples.filter(i=>!used.has(i+":2"));
  for(let j=0;j<m;j++)while(bins[j]>=2&&twos.length){const k=twos.pop();add(k,2,[j]);bins[j]-=2;}
  for(let j=0;j<m;j++)while(bins[j]>0){assert(ones.length,"packing");add(ones.pop(),1,[j]);bins[j]--;}
  for(const [g,p,q] of bridged){
   assert(!ordinal[p].has(g)&&!ordinal[q].has(g)&&!ordinal[p].has(q)&&!ordinal[q].has(p),"unclean");
  }
  assert(dir.every((x,i)=>x>=Ds[i]),"deficit");
  assert(dir.reduce((a,b)=>a+b,0)<=6*v+2*eta,"capacity");
  assert(L>=14&&v>=8&&r>=L+1,"arithmetic");
  if(d===1)assert(v>=3*m+2,"d1 arithmetic");
  if(d===3)assert(v>=5*m+4,"d3 arithmetic");
  if(d===5)assert(v>=19&&v>=5*m+14,"d5 arithmetic");
 }
 let small=0,count=0;
 const countD=[0,0,0,0,0,0];
 for(let a=7;a<=14;a++){
  for(const b of [...range(15).map(i=>a+i),a+30,a+45]){
   const L=a+b-2;
   for(let d=1;d<=5;d++){
    const E=3*(L-2)+d,r=a*b-E;
    if(E>=4*(L-3))continue;
    for(let c=Math.max(b+1,Math.floor((r-1)*L/(E+1))+1);c<=Math.min((a-1)*(b-1)-1,Math.floor(r*L/E));c++){
     if(3*c-r<=0)continue;
     run(a,b,c,d);
     count++;countD[d]++;
     if(L<20)small++;
    }
   }
  }
 }
 assert(small===40,"40 arithmetic exceptions");
 return "PASS: "+small+" small-L arithmetic classes; "+count+" complete integer routing and clean ownership checks, counts d1..d5 "+countD.slice(1).join(", ")+"; not tensor-rank or Lean verification.";
}
console.log(audit());
