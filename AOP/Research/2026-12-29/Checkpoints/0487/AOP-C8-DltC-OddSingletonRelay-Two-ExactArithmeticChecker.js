// Call check(data) with literal JSON array. Arithmetic only.
function check(data){
 let out=[];const sum=a=>a.reduce((x,y)=>x+y,0);
 for(let z of data){let {C,M,P,Q,lam,D,u,v,H,L,row,col,dA,dB,fA,fB,tmin,lower}=z,A=P-1,B=Q-1;function ok(x){if(!x)throw Error(JSON.stringify(z))}
 ok(C===8&&P+Q===M&&lam===Math.ceil(C*P*Q/M)-1&&D===C*P*Q-lam*M&&D>0&&D<C&&u+v===C-1&&H===lam-u*Q&&L===lam-v*P&&0<H&&H<Q&&0<L&&L<P);
 ok(row.length===A&&col.length===B&&row.concat(col).every(x=>x>=0&&x<=C-1)&&sum(row)+sum(col)===2*lam&&row.every(x=>Math.ceil(x/2)<=v)&&col.every(x=>Math.ceil(x/2)<=u));
 let hr=row.map(x=>C-1-x),hc=col.map(x=>C-1-x),cA=Math.min(...hc),mA=Math.max(...hc),cB=Math.min(...hr),mB=Math.max(...hr),KA=L+v-1-mA,KB=H+u-1-mB;
 ok(KA>=dA&&KB>=dB&&KA+mA-cA<=A&&KB+mB-cB<=B&&dA<L&&dB<H);
 let TA=H*A+KA*Q,TB=L*B+KB*P;for(let j=cA+1;j<=mA;j++){let x=Q-hc.filter(h=>h>=j).length;ok(x>=2);TA+=x}for(let j=cB+1;j<=mB;j++){let x=P-hr.filter(h=>h>=j).length;ok(x>=2);TB+=x}
 ok(dA===Math.max(0,TA-Q*A)&&dB===Math.max(0,TB-B*P)&&fA>=0&&fA<=Math.min(u,D-1,Q-H-1)&&fB>=0&&fB<=Math.min(v,D-1,P-L-1)&&cA+1+dA+u-fA<=C&&cB+1+dB+v-fB<=C&&tmin===4*lam&&4*D>C);
 // literal deterministic singleton/exclusive offset allocation
 let slots=[],oddR=[],oddC=[];
 for(let i=0;i<A;i++){for(let j=0;j<Math.floor(row[i]/2);j++)slots.push({r:[i,i],c:[]});if(row[i]%2)oddR.push(i)}
 for(let i=0;i<B;i++){for(let j=0;j<Math.floor(col[i]/2);j++)slots.push({r:[],c:[i,i]});if(col[i]%2)oddC.push(i)}
 let opposite=0,sameR=0,sameC=0;
 while(oddR.length&&oddC.length){slots.push({r:[oddR.shift()],c:[oddC.shift()]});opposite++}
 while(oddR.length){ok(oddR.length>=2);slots.push({r:[oddR.shift(),oddR.shift()],c:[]});sameR++}
 while(oddC.length){ok(oddC.length>=2);slots.push({r:[],c:[oddC.shift(),oddC.shift()]});sameC++}
 let exC=slots.findIndex(s=>s.r.length===0&&s.c.length===2&&s.c[0]===s.c[1]);ok(exC>=0&&slots.length===lam);[slots[0],slots[exC]]=[slots[exC],slots[0]];
 for(let i=0;i<A;i++)ok(slots.flatMap(s=>s.r).filter(x=>x===i).length===row[i]);for(let i=0;i<B;i++)ok(slots.flatMap(s=>s.c).filter(x=>x===i).length===col[i]);
 function labels(side,n,quota,freeN,d,m){
  let privateList=Array.from({length:n},()=>[]),free=[0];for(let off=1;off<slots.length;off++){let xs=slots[off][side];if(xs.length===2&&xs[0]!==xs[1])free.push(off);else if(xs.length)privateList[xs[0]].push(off)}
  ok(free.length<=freeN&&privateList.every(a=>a.length<=quota));let used=new Set(free.concat(privateList.flat())),unused=Array.from({length:lam},(_,i)=>i).filter(i=>!used.has(i));for(let ls of privateList)while(ls.length<quota){ok(unused.length);ls.push(unused.shift())}let bridge=[];while(bridge.length<quota){ok(unused.length);bridge.push(unused.shift())}while(free.length<freeN){ok(unused.length);free.push(unused.shift())}ok(unused.length===0&&new Set(privateList.flat().concat(bridge,free)).size===lam);
  for(let off=0;off<lam;off++)for(let src of slots[off][side])ok(free.includes(off)||privateList[src].includes(off));
  let del=free.filter(i=>i!==0).slice(0,d),mixed=bridge.concat(free).filter(i=>i!==0&&!del.includes(i)).slice(0,m);ok(del.length===d&&mixed.length===m);return {privateList,bridge,free,del,mixed}
 }
 labels('r',A,v,L,dA,mA);labels('c',B,u,H,dB,mB);
 let[lr,lc,w]=lower,X=lam*(A+B)-C*A*B;ok(lr>=0&&lc>=0&&lr<C&&lc<C&&w===lr*A+lc*B&&X+D-M-C<=w&&w<=X);
 out.push({C,M,P,Q,lam,D,opposite,sameR,sameC,TA,TB,dA,dB,tmin,lower,ok:true})
 }return {ok:true,records:out}
}
