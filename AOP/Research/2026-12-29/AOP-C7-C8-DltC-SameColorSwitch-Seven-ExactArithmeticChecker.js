// Arithmetic-only verification; call check(data) on literal seven JSON records.
function check(data){
 const expected=['7:45:8','7:64:10','7:108:13','7:256:29','8:50:9','8:108:11','8:162:11'].sort();
 if(data.map(z=>[z.C,z.M,z.P].join(':')).sort().join('|')!==expected.join('|'))throw Error('wrong residual list');
 const sum=a=>a.reduce((x,y)=>x+y,0),range=n=>Array.from({length:n},(_,i)=>i);
 let out=[];
 for(let z of data){
  let {C,M,P,Q,lam,D,u,v,H,L,row,col,dA,dB,swaps,k,tmin,lower}=z,A=P-1,B=Q-1;const ok=x=>{if(!x)throw Error(JSON.stringify(z))};
  ok(P+Q===M&&lam===Math.ceil(C*P*Q/M)-1&&D===C*P*Q-lam*M&&D>0&&D<C&&u+v===C-1&&H===lam-u*Q&&L===lam-v*P&&H>0&&H<Q&&L>0&&L<P);
  ok(row.length===A&&col.length===B&&row.concat(col).every(x=>Number.isInteger(x)&&x>=0&&x<=C-1)&&sum(row)+sum(col)===2*lam);
  let hr=row.map(x=>C-1-x),hc=col.map(x=>C-1-x),cA=Math.min(...hc),mA=Math.max(...hc),cB=Math.min(...hr),mB=Math.max(...hr),KA=L+v-1-mA,KB=H+u-1-mB;
  ok(cA===z.cA&&mA===z.mA&&cB===z.cB&&mB===z.mB&&KA===z.KA&&KB===z.KB&&KA>=1&&KB>=0&&KA+mA-cA<=A&&KB+mB-cB<=B&&cA+cB+2<=C);
  let b=hc.map(x=>L+v-1-x).concat(L+v-1-cA),bb=hr.map(x=>H+u-1-x).concat(H+u-1-cB);
  ok(b.every(x=>x>=0&&x<=A)&&bb.every(x=>x>=0&&x<=B));
  let TA=H*A+sum(b),TB=L*B+sum(bb);ok(TA-Q*A===dA&&TB-B*P===dB&&dA>=1&&dA<Q-1&&dB<=0);
  ok(swaps.length===dA&&k===2+dA&&tmin===k*lam&&k*D>C);
  // All LL slots explicitly. Each odd source gets an opposite-side mate; no same-side pairs here.
  let slots=[],oddR=[],oddC=[];for(let i=0;i<A;i++){for(let j=0;j<Math.floor(row[i]/2);j++)slots.push({r:[i,i],c:[]});if(row[i]%2)oddR.push(i)}
  for(let i=0;i<B;i++){for(let j=0;j<Math.floor(col[i]/2);j++)slots.push({r:[],c:[i,i]});if(col[i]%2)oddC.push(i)}
  ok(oddR.length===oddC.length);let opp=oddR.length;for(let i=0;i<opp;i++)slots.push({r:[oddR[i]],c:[oddC[i]]});
  let j0=slots.findIndex(s=>s.r.length===0&&s.c.length===2);ok(j0>=0&&slots.length===lam);[slots[0],slots[j0]]=[slots[j0],slots[0]];
  for(let i=0;i<A;i++)ok(slots.flatMap(s=>s.r).filter(x=>x===i).length===row[i]);for(let i=0;i<B;i++)ok(slots.flatMap(s=>s.c).filter(x=>x===i).length===col[i]);
  function privateGroups(side,n,quota,nFree,zeroBridge){
   let priv=range(n).map(()=>[]),free=zeroBridge?[]:[0],bridge=zeroBridge?[0]:[];ok(!zeroBridge||quota>0);
   for(let off=1;off<lam;off++){let arr=slots[off][side];if(arr.length){ok(arr.length===1||arr[0]===arr[1]);if(priv[arr[0]].length<quota)priv[arr[0]].push(off);else free.push(off)}}
   ok(free.length<=nFree);let used=new Set(priv.flat().concat(free,bridge)),unused=range(lam).filter(i=>!used.has(i));
   for(let l of priv)while(l.length<quota){ok(unused.length);l.push(unused.shift())}while(bridge.length<quota){ok(unused.length);bridge.push(unused.shift())}while(free.length<nFree){ok(unused.length);free.push(unused.shift())}
   ok(unused.length===0&&new Set(priv.flat().concat(free,bridge)).size===lam);
   for(let off=0;off<lam;off++)for(let s of slots[off][side])ok(priv[s].includes(off)||free.includes(off));
   return {priv,bridge,free};
  }
  let gr=privateGroups('r',A,v,L,true),gc=privateGroups('c',B,u,H,false);
  let beta=gr.free[0];ok(beta!==undefined&&beta!==0);
  let mixedA=gr.bridge.concat(gr.free).filter(x=>x!==0&&x!==beta).slice(0,mA),mixedB=gc.bridge.concat(gc.free).filter(x=>x!==0).slice(0,mB);
  ok(mixedA.length===mA&&mixedB.length===mB);let fullA=range(lam).filter(x=>x!==0&&!mixedA.includes(x)&&!gr.priv.flat().includes(x));
  ok(fullA.length===KA&&fullA.includes(beta));
  let allowed=b.map((_,i)=>fullA.concat(mixedA.filter((x,j)=>j>=((i<B)?hc[i]:cA))));
  ok(allowed.every((ls,i)=>ls.length===b[i]&&ls.includes(beta)));
  for(let x of new Set(allowed.flat()))ok(allowed.filter(ls=>ls.includes(x)).length>=2);
  // literal cyclic col assignment + overlap at distinct nonbridge rows.
  let a=0,columns=range(A).map(()=>[]),cand=range(Q).map(()=>[]);
  for(let i=0;i<Q;i++)for(let t=0;t<b[i];t++){let j=a++%A;cand[i].push(j);columns[j].push(i)}
  ok(Math.min(...columns.map(x=>x.length))>=dA+1);
  let chosen=[],used=new Set();for(let j=0;j<A;j++){let r=columns[j].length-(Q-H);ok(r>=0);for(let i of columns[j])if(r>0&&i<B&&!used.has(i)){chosen.push([i,j]);used.add(i);r--}ok(r===0)}
  ok(JSON.stringify(chosen)===JSON.stringify(swaps));
  let swMap=new Map(swaps.map(([i,j])=>[i,j]));ok(swMap.size===dA);
  let colPiv=new Map(),rowPiv=new Map(),deletions=[],rowLabels=gc.free;ok(rowLabels.length===H);
  for(let i=0;i<Q;i++){let js=cand[i],gs=allowed[i].slice();if(swMap.has(i)){let j=swMap.get(i),p=js.indexOf(j),bp=gs.indexOf(beta);ok(p>=0&&bp>=0);[gs[p],gs[bp]]=[beta,gs[p]];}for(let t=0;t<js.length;t++){let j=js[t],g=gs[t];if(swMap.get(i)===j){ok(g===beta);deletions.push(['c',i,g])}else colPiv.set(i+':'+j,['c',i,g])}}
  for(let j=0;j<A;j++){let ii=range(Q).filter(i=>!cand[i].includes(j)||swMap.get(i)===j);ok(ii.length===H);for(let t=0;t<H;t++){let i=ii[t],g=rowLabels[t];if(swMap.get(i)===j)deletions.push(['r',g,j]);else rowPiv.set(i+':'+j,['r',g,j])}}
  ok(new Set(deletions.map(x=>x.join(':'))).size===2*dA&&colPiv.size+rowPiv.size===Q*A-dA&&[...colPiv.keys()].every(x=>!rowPiv.has(x)));
  let colTarget=new Set([...colPiv.values()].map(x=>x.join(':'))),rowTarget=new Set([...rowPiv.values()].map(x=>x.join(':')));ok(colTarget.size===colPiv.size&&rowTarget.size===rowPiv.size);
  for(let i=0;i<Q;i++)for(let g of allowed[i])ok(colTarget.has(['c',i,g].join(':'))||deletions.some(x=>x.join(':')===['c',i,g].join(':')));
  for(let j=0;j<A;j++)for(let g of rowLabels)ok(rowTarget.has(['r',g,j].join(':'))||deletions.some(x=>x.join(':')===['r',g,j].join(':')));
  ok(HP(L,H,P,Q)===P*Q-D&&Q*P-1>=P*Q-D);
  // exact graph owner count, degrees and colors, one component.
  let edges=new Set();const e=(r,c)=>r+':'+c, add=(r,c)=>{ok(!edges.has(e(r,c)));edges.add(e(r,c))},del=(r,c)=>{ok(edges.delete(e(r,c)))};
  for(let g=0;g<k;g++)for(let i=0;i<Q;i++)for(let j=0;j<P;j++)add(g*Q+i,g*P+j);
  del(Q-1,P-1);del(2*Q-1,2*P-1);add(Q-1,2*P-1); // low col P-1, low row 2Q-1
  swaps.forEach(([i,j],s)=>{let g=s+2;del(i,j);del(g*Q+i,g*P+j);add(i,g*P+j);add(g*Q+i,j)});
  ok(edges.size===k*P*Q-1);
  let rs0=range(k*Q).map(()=>[]),cs0=range(k*P).map(()=>[]);for(let ij of edges){let[r,c]=ij.split(':').map(Number);rs0[r].push(c);cs0[c].push(r)}
  for(let r=0;r<k*Q;r++){let cs=rs0[r];ok(cs.length===P-(r===2*Q-1?1:0)&&new Set(cs.map(c=>c%P)).size===cs.length)}
  for(let c=0;c<k*P;c++){let rs=cs0[c];ok(rs.length===Q-(c===P-1?1:0)&&new Set(rs.map(r=>r%Q)).size===rs.length)}
  let [lr,lc,w]=lower,X=lam*(A+B)-C*A*B;ok(lr>=0&&lc>=0&&lr<C&&lc<C&&w===lr*A+lc*B&&X+D-M-C<=w&&w<=X);
  out.push({C,M,P,Q,lam,D,opposite:opp,swaps:dA,Aregular:Q*A-dA,Bsurplus:-dB,reserveSurplus:D-1,ownerCount:edges.size,k,tmin,lower,ok:true})
 }return {ok:true,records:out};
 function HP(L,H,P,Q){return H*P+L*Q}
}
