/*
Original V24 Appendix S.2(3) two-owner split and receiver packing.
Use exactly the original weight formula (56), per-position arms, and greedy
seat assignment of Lemma7.35.  Positive plans retain full owner/receiver data.
A failed/timed out search is NOT proof of nonhit or of a defect.
*/
const fs=require('fs'),path=require('path'),dir=__dirname;
const D=JSON.parse(fs.readFileSync(path.join(dir,'FA-Hall738-left.json'))).filter(v=>v[2]<=2*v[5]-6&&(2*v[3])%v[0]!==0&&(2*v[3])%v[1]!==0);
function make(a,b,c,r){
 const L=a+b-2,E=a*b-r,sig=r*L-c*E,M=Array.from({length:a},(_,i)=>Math.floor((i+1)*r/a)-Math.floor(i*r/a));
 const d=M.map((x,i)=>x+M[(i+1)%a]-b),K=M.map(x=>b-x),ell=d.map((_,g)=>c-b-d[(g+a-1)%a]);
 const N=d.map((_,g)=>r-b-d[(g+a-1)%a]),X=K.map((x,g)=>x*ell[g]-N[g]),sg=M.map((_,g)=>Math.floor((g+1)*sig/a)-Math.floor(g*sig/a));
 const S=M.map((x,i)=>x*d[i]),Z=X.map((x,g)=>x+sg[g]);return {a,b,c,r,L,E,sig,M,d,K,ell,N,X,sg,S,Z}
}
const cache=new Map();
function masks(d,p,y,maxQ=2){
 let ans=[];
 for(let q=Math.min(d,p-d-1);q>=0;q--){
  let k=p-q,w=[...Array.from({length:d},(_,j)=>k+d+1-2*(j+1)),...Array.from({length:q},(_,j)=>d+q+1-2*(j+1))];
  if(w.reduce((a,b)=>a+b,0)!==d*p)throw Error('weight total');
  if(y<0||y>d*p)continue;
  let bits=Array(y+1).fill(null);bits[0]=0n;
  for(let i=0;i<w.length;i++)for(let z=y;z>=w[i];z--)if(bits[z]===null&&bits[z-w[i]]!==null)bits[z]=bits[z-w[i]]|(1n<<BigInt(i));
  if(bits[y]===null)continue;
  let mask=bits[y],bs=Array.from({length:d},(_,j)=>Number((mask>>BigInt(j))&1n)),ts=Array.from({length:q},(_,j)=>Number((mask>>BigInt(d+j))&1n));
  let counts=[];
  for(let v=1;v<=k;v++)counts.push(bs.slice(0,Math.min(v-1,d)).reduce((a,b)=>a+b,0)+Math.max(0,d-v+1)*(bs[v-1]||0));
  for(let h=1;h<=q;h++)counts.push(ts.slice(0,h-1).reduce((a,b)=>a+b,0)+(d-h+1)*ts[h-1]);
  if(counts.length!==p||counts.some(x=>x<0||x>d)||counts.reduce((a,b)=>a+b,0)!==y)throw Error('arms formula');
  ans.push({p,k,q,mask:String(mask),weights:w,toB:counts});
  if(ans.length>=maxQ)break;
 }
 return ans;
}
function plans(M,d,y,mode){
 const key=[M,d,y,mode].join(',');
 if(cache.has(key))return cache.get(key);
 let ans=[],seen=new Set();
 for(let p=mode==='single'?M:d+1;p<=M;p++){
  let pp=M-p;if(pp>0&&pp<d+1)continue;
  for(let side of pp?[0,1]:[0]){
   let z=y-(side===1?pp*d:0);
   for(let special of masks(d,p,z,2)){
    let groups=[special];if(pp)groups.push({p:pp,k:pp,q:0,mask:side?String((1n<<BigInt(d))-1n):'0',weights:Array.from({length:d},(_,j)=>pp+d+1-2*(j+1)),toB:Array(pp).fill(side?d:0)});
    let toA=groups.map(g=>g.toB.map(x=>d-x)),toB=groups.map(g=>g.toB);
    let signatures=JSON.stringify([toA,toB]);if(seen.has(signatures))continue;seen.add(signatures);
    ans.push({groups,toA,toB});
   }
  }
 }
 if(cache.size>50000)cache.clear();cache.set(key,ans);return ans;
}
function pack(ell,K,d1,d2,left,right,wantDetails=false){
 // g gets left's second-target groups and right's first-target groups.
 let groups=[];
 for(let [who,arr] of [[0,left.toB],[1,right.toA]])for(let j=0;j<arr.length;j++){
   let n=arr[j];if(!n.some(x=>x>0))continue;
   if(n.length>ell)return null;
   let w=n.map((z,i)=>({weight:z+1,pos:i})).sort((a,b)=>b.weight-a.weight||a.pos-b.pos);
   groups.push({who,j,w,largest:w[0].weight})
 }
 groups.sort((a,b)=>b.largest-a.largest||a.who-b.who||a.j-b.j);
 let loads=Array(ell).fill(0),seats=[];
 for(let g of groups){
   let order=Array.from({length:ell},(_,i)=>i).sort((a,b)=>loads[a]-loads[b]||a-b);
   let s=[];
   for(let j=0;j<g.w.length;j++){
    let ix=order[j];loads[ix]+=g.w[j].weight;if(loads[ix]>K)return null;
    if(wantDetails)s.push([g.w[j].pos,ix,g.w[j].weight])
   }
   if(wantDetails)seats.push({who:g.who,group:g.j,assignment:s});
 }
 return wantDetails?{loads,seats}:true;
}
function solve(p,deadline){
 const{a,b,c,r,M,d,K,ell,N,X,sg,S,Z}=p,idx=i=>(i%a+a)%a;
 if(d.some(x=>x<1)||Z.some(x=>x<0)||ell.some(x=>x<1)||K.some(x=>x<1)||S.reduce((a,b)=>a+b,0)!==Z.reduce((a,b)=>a+b,0))return {status:'not_applicable'};
 let failures=0;
 for(let s=2;s<=a-2;s++){
   let pref=[],total=0;for(let i=0;i<a;i++){total+=S[i]-Z[idx(i+s)];pref.push(total)}
   if(total)throw Error('total not 0');
   let lo=-Math.min(0,...pref),hi=Math.min(...pref.map((x,i)=>S[i]-x));if(lo>hi)continue;
   let mid=Math.floor((lo+hi)/2),smallH=[mid];
   for(let d=1;d<=5;d++){if(mid+d<=hi)smallH.push(mid+d);if(mid-d>=lo)smallH.push(mid-d)}
   const opts=[['single',smallH],['double',Array.from({length:hi-lo+1},(_,i)=>lo+i)]];
   for(let [mode,Hs] of opts)for(let H of Hs){
    if(Date.now()>deadline)return {status:'timeout',s,mode,H,failures};
    let ys=pref.map(x=>x+H);
    let dom=M.map((m,i)=>plans(m,d[i],ys[i],mode).filter(q=>q.toA.every(w=>!w.some(x=>x>0)||w.length<=ell[idx(i+s)])&&q.toB.every(w=>!w.some(x=>x>0)||w.length<=ell[idx(i+s+1)])));
    if(dom.some(x=>!x.length)){failures++;continue}
    let anchor=dom.reduce((best,x,i)=>x.length<dom[best].length?i:best,0),pcache=Array.from({length:a},()=>new Map());
    function compatible(i,prev,cur){
      let key=prev*dom[i].length+cur,x=pcache[i].get(key);
      if(x===undefined){let j=idx(i-1),g=idx(i+s);x=!!pack(ell[g],K[g],d[j],d[i],dom[j][prev],dom[i][cur]);pcache[i].set(key,x)}
      return x;
    }
    for(let start=0;start<dom[anchor].length;start++){
      let old=[start],back=[],ok=true;
      for(let step=1;step<a;step++){
       let i=idx(anchor+step),next=[],parents=new Map();
       for(let v=0;v<dom[i].length;v++)for(let u of old)if(compatible(i,u,v)){parents.set(v,u);next.push(v);break}
       if(!next.length){ok=false;break}back.push(parents);old=next;
      }
      if(!ok)continue;
      let end=old.find(x=>compatible(anchor,x,start));if(end===undefined)continue;
      let chosen=Array(a).fill(-1),cur=end;
      chosen[idx(anchor+a-1)]=end;
      for(let step=a-1;step>=1;step--){cur=back[step-1].get(cur);chosen[idx(anchor+step-1)]=cur}
      if(chosen[anchor]!==start)throw Error('cycle reconstruct');
      let plans0=chosen.map((v,i)=>dom[i][v]),receiver=[];
      for(let i=0;i<a;i++){
        let j=idx(i-1),g=idx(i+s),pack0=pack(ell[g],K[g],d[j],d[i],plans0[j],plans0[i],true);
        if(!pack0||ys[i]+Z[g]!==ys[j]+S[i])throw Error('native balance or pack');
        let paid=plans0[j].toB.flat().reduce((a,b)=>a+b,0)+plans0[i].toA.flat().reduce((a,b)=>a+b,0);
        if(paid!==Z[g]||paid<X[g])throw Error('payment');
        receiver.push({g,paid,...pack0});
      }
      return {status:'positive',s,H,mode,lo,hi,ys,plans:plans0,receiver,nativeCells:X.every(x=>x>=0)};
    }
    failures++;
   }
 }
 return {status:'not_found',failures};
}
function main(){
 let N=Number(process.argv[2]||D.length),off=Number(process.argv[3]||0),ms=Number(process.argv[4]||2000);
 let data=D.slice(off,off+N),rows=[],left=[],cnt={},st=Date.now();
 for(let v of data){
  const p=make(...v.slice(0,4)),x=solve(p,Date.now()+ms),k=x.status+(x.status==='positive'?'_'+x.mode+'_'+x.nativeCells:'');cnt[k]=(cnt[k]||0)+1;
  if(x.status==='positive')rows.push(v.concat([x.s,x.H,x.mode,x.nativeCells,JSON.stringify(x)]).join('\t'));else left.push({v,detail:x});
 }
 const name='FA-S2pack-'+off+'-'+N;
 fs.writeFileSync(path.join(dir,name+'-positive.tsv'),'a\tb\tc\tr\tE\tL\tcLow\tgcd\ts\tH\tmode\tnativeCells\tdata\n'+rows.join('\n')+'\n');
 fs.writeFileSync(path.join(dir,name+'-left.json'),JSON.stringify(left));
 console.log(JSON.stringify({n:data.length,positive:rows.length,left:left.length,cnt,seconds:(Date.now()-st)/1000},null,2));
}
if(require.main===module)main();
module.exports={make,solve};
