// Independent exact replay; run with Node.
const replay=function replay(){
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
 const mul=xs=>xs.reduce((a,b)=>a*BigInt(b),1n);
 function rat(a,b=1n){a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return [a/g,b/g]}
 const times=(x,y)=>rat(x[0]*y[0],x[1]*y[1]),eq=(x,y)=>x[0]*y[1]===x[1]*y[0];
 function assert(x){if(!x)throw Error('assertion failed')}
 function factors(n){let a=[];for(let p=2;p*p<=n;p++)if(n%p===0){let e=0;while(n%p===0){n/=p;e++}a.push([p,e])}if(n>1)a.push([n,1]);return a}
 const prime=n=>n>=2&&factors(n).length===1&&factors(n)[0][1]===1;
 function row(p){const f=factors(p+1);let m=1,ch=[];for(const [q,e] of f){if(q===2||q===5)m*=q**e;else{if(e!==1)return null;ch.push(q)}}return {m,ch}}
 function close(root){const rows=new Map(),todo=[root];while(todo.length){const p=todo.pop();if(rows.has(p)||p===2||p===5||!prime(p))return null;const r=row(p);if(!r)return null;rows.set(p,r);todo.push(...r.ch)}return rows}
 const stats={forests:0,prefixes:0,denominators:0,gaps:0,source:0};
 function inspect(rows){const P=[...rows.keys()].sort((a,b)=>a-b),par=new Map();for(const [p,r] of rows){for(const q of r.ch){assert(rows.has(q)&&!par.has(q));par.set(q,p)}}
 const pure=p=>rows.get(p).m===2&&rows.get(p).ch.length===1;
 const events=new Set();for(const p of P){if(!par.has(p)||!pure(p))events.add(p);if(!pure(p))for(const q of rows.get(p).ch)events.add(q)}
 const abundance=list=>list.reduce((a,p)=>times(a,rat(p+1,p)),[1n,1n]);
 if(!P.length)return [1n,1n];stats.forests++;
 for(const B of new Set([2,...P,...P.map(p=>p-1)])){
 const S=P.filter(p=>p<=B),front=S.filter(p=>!par.has(p)||par.get(p)>B),ev=[...events].filter(p=>p<=B),active=front.filter(p=>par.has(p)&&pure(par.get(p)));
 const L=S.filter(p=>!rows.get(p).ch.length).length,K=S.filter(p=>rows.get(p).ch.length&&rows.get(p).m!==2).length;
 assert(ev.length<=4*L+2*K);
 const f=abundance(S);assert(eq(f,rat(mul(S.map(p=>rows.get(p).m)),mul(front))));
 let R=f;const selected=[];let D=1n;
 for(const p of front){let q=p;if(active.includes(p)){R=times(R,rat(p,p-1));assert((p-1)%3===0);while(pure(q))q=rows.get(q).ch[0];D*=BigInt(q-1)}else D*=BigInt(q);selected.push(q)}
 assert(new Set(selected).size===selected.length&&selected.every(q=>ev.includes(q)));
 assert(D%R[1]===0n&&R[1]<=mul(ev));
 if(S.length){let d=R[1];for(const p of [2n,5n])while(d%p===0n)d/=p;assert(d>1n)}else assert(eq(R,rat(1)));
 stats.prefixes++;stats.denominators++;
 const next=Math.min(...[...events].filter(q=>q>B),2*P.at(-1)+2),C=next-1;
 if(C>=2*B&&C>=3){let excess=[1n,1n];for(let p of active){while(par.has(p)&&pure(par.get(p))&&par.get(p)<=C)p=par.get(p);assert(2*p-1>C);excess=times(excess,rat(p,p-1))}assert(eq(R,times(abundance(P.filter(p=>p<=C)),excess)));stats.gaps++}
 }return abundance(P)}
 const pool=[];for(let p=3;p<=5000;p+=2){if(p===5||!prime(p))continue;const r=close(p);if(r){pool.push(r);inspect(r)}}
 for(let i=0;i<pool.length;i++){let a=pool[i],b=pool[(i*31+17)%pool.length];if([...a.keys()].every(p=>!b.has(p)))inspect(new Map([...a,...b]))}
 for(const [a,e,P] of [[1,0,[3]],[2,1,[3]],[6,1,[3,7,13]],[18,4,[3,7,11,13,19,37,79,109,157,313]]]){
 const rows=new Map(P.map(p=>[p,row(p)]));inspect(rows);if(!e)continue;
 const own=new Map();for(const [b,n] of [[2,a],[5,e]]){const roots=factors(b**n+1).filter(([p])=>p!==2&&p!==5).map(([p])=>p),todo=[...roots];while(todo.length){const p=todo.pop();assert(!own.has(p));own.set(p,b);todo.push(...rows.get(p).ch)}}
 assert(own.size===P.length);let X=factors(2**a+1).find(([p])=>p===5)?.[1]||0,Y=0;
 for(const [p,r] of rows){const f=factors(r.m);if(own.get(p)===2)X+=f.find(([q])=>q===5)?.[1]||0;else Y+=f.find(([q])=>q===2)?.[1]||0}
 for(const [b,n,T] of [[2,a,rat(5n**BigInt(X),2n**BigInt(Y))],[5,e,rat(2n**BigInt(Y+1),5n**BigInt(X))]]){const sub=new Map([...rows].filter(([p])=>own.get(p)===b)),F=inspect(sub);assert(eq(T,times(F,rat(BigInt(b)**BigInt(n)+1n,BigInt(b)**BigInt(n)))));stats.source++}
 }return stats;
};
console.log(JSON.stringify(replay()));
