// Exhaustive arithmetic-only verifier. Call check(manifest, tables) with tables ordered as manifest.files.
// No search for missing witnesses, no tangent-rank computation.
function check(manifest,tables){
 const products=C=>{let M=new Set();function p(g,s,n,m){if(s===0){if(n>=2)M.add(m);return}for(let i=g;i<=s;i++)p(i,s-i,n+1,m*(i+1))}p(1,C+1,0,1);return [...M].sort((a,b)=>a-b)};
 const fail=(s,x)=>{throw Error(s+' '+JSON.stringify(x))},key=(C,M,P,lam)=>[C,M,P,lam].join(':'),range=n=>Array.from({length:n},(_,i)=>i);
 let seen=new Set(),counts={},tot=0;
 for(let C of [7,8]){if(JSON.stringify(manifest.counts[C].products)!==JSON.stringify(products(C)))fail('core products',C);counts[C]={whole:0,even:0}}
 for(let f=0;f<manifest.files.length;f++){
  let {C,type,count}=manifest.files[f],rows=tables[f];if(rows.length!==count)fail('table size',f);
  for(let row of rows){
   let [M,P,lam]=row,Q=M-P,A=P-1,B=Q-1,L0=Math.ceil(C*P*Q/M),D=C*P*Q-(L0-1)*M,Dl=C*P*Q-lam*M,X=(lam-1)*(A+B)-C*A*B;
   if(!products(C).includes(M)||P<C+1||Q<P||!(lam===L0||lam===L0-1)||D<C||seen.has(key(C,M,P,lam)))fail('coverage key',[C,row]);
   seen.add(key(C,M,P,lam));let upper=lam===L0-1;
   if(type==='whole'){
    let [,,,h,z]=row,N=h*A+z*B;
    if(row.length!==5||h<0||z<0||h>Math.min(C-1,lam-1)||z>Math.min(C-1,lam-1)|| (upper?(N<X||N>X+Dl-C):(N>X||N<X+Dl-C)))fail('whole signed window',[C,row]);
   }else if(type==='even'){
    let [,,,u,r,side]=row,v=C-1-u,H0=lam-1-u*B,G0=lam-1-v*A,S=lam-A*r,R=A*r;
    if(row.length!==6||u<0||v<0||r<0||2*r>C-1||H0<0||G0<0||S<0||!(side===0||side===1))fail('even baseline',[C,row]);
    let s=Math.floor(S/B),n=S-s*B,s1=s+Number(n>0),h=C-1-2*r,hmax=C-1-2*s,hmin=C-1-2*s1;
    if(h>H0||hmin<0||hmax<hmin||hmax>G0||G0-hmin>A)fail('even nested profile',[C,row]);
    let hh=range(B).map(i=>i<n?hmin:hmax),N=h*A+hh.reduce((x,y)=>x+y,0),HH= (H0-h)*A+hh.reduce((x,y)=>x+G0-y,0);
    if(N!==X+Dl-C||HH-A*B!==C-Dl||(upper?HH>A*B:HH<A*B))fail('even rank sign',[C,row]);
    let fR=G0+1-hmax,fC=H0+1-h,eR=A*Math.max(0,r-v), eC=(B-n)*Math.max(0,s-u)+n*Math.max(0,s1-u);
    if(side===0?!(R>=h+1&&S>=hmax&&Math.max(1,eR)<=fR&&eC+1<=fC):!(R>=h&&S>=hmax+1&&eR+1<=fR&&Math.max(1,eC)<=fC))fail('even exact allocation inequalities',[C,row]);
    // Reconstruct deterministic actual cyclic offset allocations, including 0/excess rule.
    let ownR=side===0?range(R):range(R).map(i=>i+1),ownC=range(lam).filter(i=>!ownR.includes(i));
    if(ownR.length!==R||ownC.length!==S||((side===0)!==ownR.includes(0)))fail('owned groups',row);
    let fr=new Set(ownC.filter(x=>x!==0).slice(0,hmax)),fc=new Set(ownR.filter(x=>x!==0).slice(0,h));
    if(fr.size!==hmax||fc.size!==h||[...fr].some(x=>fc.has(x)))fail('forbidden',row);
    function arrange(owned,counts,quota,freeCount,forbid){
     let lists=[],a=0;for(let c of counts){lists.push(owned.slice(a,a+c));a+=c}if(a!==owned.length)fail('slots',row);
     let freeNeed=lists.flatMap(ls=>ls.slice(quota));
     if(owned.includes(0)&&freeNeed.length&&!freeNeed.includes(0)){let i=lists.findIndex(ls=>ls.includes(0)),j=lists.findIndex(ls=>ls.length>quota),ii=lists[i].indexOf(0),jj=quota;[lists[i][ii],lists[j][jj]]=[lists[j][jj],lists[i][ii]];}
     let free=new Set([0,...lists.flatMap(ls=>ls.slice(quota))]);if(free.size>freeCount||[...free].some(x=>forbid.has(x)))fail('free initial',row);
     let priv=lists.map(ls=>ls.filter(x=>!free.has(x)));for(let i of range(lam))if(free.size<freeCount&&!forbid.has(i)&&!free.has(i)){free.add(i);for(let ls of priv){let t=ls.indexOf(i);if(t>=0)ls.splice(t,1)}}
     if(free.size!==freeCount||priv.some(ls=>ls.length>quota))fail('free completion',row);
     let used=new Set([...free,...forbid,...priv.flat()]),unused=range(lam).filter(x=>!used.has(x));for(let ls of priv)while(ls.length<quota){if(!unused.length)fail('private fill',row);ls.push(unused.shift())}
     if(unused.length||new Set([...free,...forbid,...priv.flat()]).size!==lam||priv.flat().includes(0))fail('private partition',row);
     for(let i=0;i<lists.length;i++)if(lists[i].some(x=>forbid.has(x)||(!free.has(x)&&!priv[i].includes(x))))fail('LL actual eligibility',row);
     return lists;
    }
    let rl=arrange(ownR,range(A).map(()=>r),v,fR,fr),cl=arrange(ownC,range(B).map(i=>i<n?s1:s),u,fC,fc);if(new Set(rl.flat().concat(cl.flat())).size!==lam)fail('all LL rows',row);
   }else fail('record type',type);
   counts[C][type]++;tot++;
  }
 }
 let exact=0;for(let C of [7,8])for(let M of products(C))for(let P=C+1;P<=Math.floor(M/2);P++){let Q=M-P,L0=Math.ceil(C*P*Q/M),D=C*P*Q-(L0-1)*M;if(D<C)continue;for(let lam of [L0,L0-1]){exact++;if(!seen.has(key(C,M,P,lam)))fail('missing sign',[C,M,P,lam])}}
 if(exact!==seen.size||tot!==manifest.total)fail('total',exact);for(let C of [7,8])if(counts[C].whole!==manifest.counts[C].whole||counts[C].even!==manifest.counts[C].even)fail('per-C count',C);
 return {ok:true,total:tot,counts,complete:true};
}
