function verify(){
const Q=[5,7,11,13,17], M=85085, p=4999;
const check=(x)=>{if(!x)throw Error("certificate failure")};
for(let k=2;k*k<=p;k++)check(p%k!==0);
const V=Array.from({length:M},(_,r)=>r).filter(r=>Q.every(q=>r%q!==0&&(q===5||r%q!==q-1)));
const I=new Map(V.map((v,i)=>[v,i])),G=V.map(()=>[]),T=V.map(()=>[]);
for(let i=0;i<V.length;i++)for(const m of [2,50]){let j=I.get((m*V[i]-1)%M);if(j!==undefined){G[i].push([j,m]);T[j].push(i)}}
const seen=new Set(),order=[];
for(let i=0;i<V.length;i++)if(!seen.has(i)){seen.add(i);let S=[[i,0]];while(S.length){let a=S[S.length-1],v=a[0];if(a[1]===G[v].length){S.pop();order.push(v);continue}let w=G[v][a[1]++][0];if(!seen.has(w)){seen.add(w);S.push([w,0])}}}
const C=V.map(()=>-1),parts=[];
for(let k=order.length-1;k>=0;k--){let i=order[k];if(C[i]>=0)continue;let c=parts.length,part=[],S=[i];C[i]=c;while(S.length){let v=S.pop();part.push(v);for(let w of T[v])if(C[w]<0){C[w]=c;S.push(w)}}parts.push(part)}
const mixed=[],sizes=[],D=parts.map(()=>new Map());let i2=0,i50=0,e50=0;
for(let c=0;c<parts.length;c++){let part=parts[c],E=new Map();for(let v of part){let es=G[v].filter(([w,m])=>C[w]===c);E.set(v,es);for(let [w,m] of G[v]){if(C[w]===c){if(m===2)i2++;else i50++}else{if(m===50)e50++;D[c].set(C[w],Math.max(D[c].get(C[w])||0,+(m===50)))}}}
let b=part.some(v=>E.get(v).some(([w,m])=>m===50));mixed.push(+b);if(!b)continue;
sizes.push(part.length);check(part.every(v=>E.get(v).length===1));
let v=part[0],S=new Set(),word=[];while(!S.has(v)){S.add(v);let [w,m]=E.get(v)[0];word.push(m);v=w}
check(v===part[0]&&S.size===part.length&&word.length%3===0&&[0,1,2].some(j=>word.every((m,i)=>m===[2,50,50][(i+j)%3])));
}
for(let j=0;j<3;j++){let A=1,B=0;for(let i=0;i<3;i++){let m=[2,50,50][(i+j)%3];A*=m;B=m*B+1}check(A%p===1&&B%p!==0)}
let indeg=parts.map(()=>0);for(let d of D)for(let w of d.keys())indeg[w]++;
let queue=indeg.flatMap((k,i)=>k===0?[i]:[]),dp=mixed.map(x=>x*2*(p-1)),hits=mixed.slice();
for(let k=0;k<queue.length;k++){let c=queue[k];for(let [w,e] of D[c]){dp[w]=Math.max(dp[w],dp[c]+e+mixed[w]*2*(p-1));hits[w]=Math.max(hits[w],hits[c]+mixed[w]);if(--indeg[w]===0)queue.push(w)}}
check(queue.length===parts.length);
const result={M,p,D:M*p,states:V.length,edges:G.reduce((s,e)=>s+e.length,0),scc:parts.length,i2,i50,e50,sizes:sizes.sort((a,b)=>a-b),maxMixed:Math.max(...hits),bound:Math.max(...dp)};
check(JSON.stringify(result)===JSON.stringify({M:85085,p:4999,D:425339915,states:29700,edges:32640,scc:29540,i2:81,i50:90,e50:19110,sizes:[3,12,24,24,24,24,24],maxMixed:1,bound:10098}));return result
}
console.log(JSON.stringify(verify()));
