/* Finite arithmetic regression only; the paper theorem uses Grieve-Wang. */
function audit(){
 const chk=(x,m)=>{if(!x)throw Error(m)};
 const pow=(b,e)=>BigInt(b)**BigInt(e);
 const prod=xs=>xs.reduce((a,b)=>a*b,1n);
 const fac=n=>{const f=new Map();for(let q=2n;q*q<=n;q=q===2n?3n:q+2n){let k=0;while(n%q===0n){n/=q;k++}if(k)f.set(q,k)}if(n>1n)f.set(n,1);return f};
 const ordinary=p=>p!==2n&&p!==5n;
 const sum=xs=>xs.reduce((a,b)=>a+b,0);
 const abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
 const F=ns=>{let a=1n,b=1n;for(let p of ns){a*=p+1n;b*=p;const g=gcd(a,b);a/=g;b/=g}return [a,b]};
 let seed=1052;
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const nodes=t=>[t,...t.ch.flatMap(nodes)];
 const label=(t,b,g)=>pow(b,t.h)*pow(g,t.w)*prod(t.ch.map(c=>label(c,b,g)))-1n;
 const parse=s=>s===""?[]:s.split(",").map(Number);
 const polyAdd=(p,q)=>{const r=new Map(p);for(const [k,v] of q){r.set(k,(r.get(k)||0n)+v);if(r.get(k)===0n)r.delete(k)}return r};
 const polyMul=(p,q)=>{const r=new Map();for(const [a,v] of p)for(const [b,w] of q){const y=parse(b),k=parse(a).map((x,i)=>x+y[i]).join(",");r.set(k,(r.get(k)||0n)+v*w);if(r.get(k)===0n)r.delete(k)}return r};
 const polyEval=(p,vs)=>{let r=0n;for(const [a,c] of p)r+=c*prod(parse(a).map((e,i)=>vs[i]**BigInt(e)));return r};
 const cnt={synthetic_forests:0,actual_source_forests:0,actual_root_collections:0,polynomial_evaluations:0,multilinear_bounds:0,residual_vertex_bounds:0,coefficient_norm_bounds:0,exact_cancellations:0,transformations:0,laurent_clearings:0,slow_lattice_relations:0};
 function checkForest(ts,b,mark){
   const g=7-b,vs=ts.flatMap(nodes),k=mark.length,m=new Map(mark.map((v,i)=>[v,i])),z=Array(k).fill(0).join(",");
   let H=sum(vs.map(t=>t.h)),W=sum(vs.map(t=>t.w)),L=sum(vs.filter(v=>!m.has(v)).map(t=>t.w));
   function pol(t){let e=Array(k).fill(0);if(m.has(t))e[m.get(t)]=1;let p=new Map([[e.join(","),pow(b,t.h)*(m.has(t)?1n:pow(g,t.w))]]);for(const c of t.ch)p=polyMul(p,pol(c));return polyAdd(p,new Map([[z,-1n]]))}
   let p=new Map([[z,1n]]);for(const t of ts)p=polyMul(p,pol(t));
   const r=prod(ts.map(t=>label(t,b,g)));
   chk(polyEval(p,mark.map(t=>pow(g,t.w)))===r,"recursive evaluation");cnt.polynomial_evaluations++;
   chk(p.size<=2**k&&[...p.keys()].every(s=>parse(s).every(x=>x===0||x===1)),"multilinearity");cnt.multilinear_bounds++;
   chk(vs.length<=H+L+k,"vertex count");cnt.residual_vertex_bounds++;
   chk([...p.values()].reduce((a,v)=>a+abs(v),0n)<=pow(2,vs.length)*pow(b,H)*pow(g,L),"norm");cnt.coefficient_norm_bounds++;
   const labels=vs.map(t=>label(t,b,g));chk(labels.every(x=>x>=1n),"positive");
   const [f0,f1]=F(labels);chk(r*f0===pow(b,H)*pow(g,W)*f1,"cancellation");cnt.exact_cancellations++;
   return {p,k,mark,root:r};
 }
 function randomTree(b,d=0){return {h:b===2?1+rnd(5):rnd(5),w:b===2?rnd(5):1+rnd(5),ch:Array.from({length:d<2?rnd(3):0},()=>randomTree(b,d+1))}}
 const examples=[];
 for(let i=0;i<600;i++){const b=i%2?2:5;let ts=Array.from({length:1+rnd(3)},()=>randomTree(b)),vs=ts.flatMap(nodes),mark=vs.filter(()=>rnd(3)===0).slice(0,4);let r=checkForest(ts,b,mark);cnt.synthetic_forests++;if(r.k>=2&&examples.length<120)examples.push({b,...r})}
 function forestOf(Q,b){const g=7-b,f=fac(Q),seen=new Set();if([...f].some(([p,j])=>ordinary(p)&&j!==1))return null;function tree(p){if(seen.has(p))throw Error("collision");seen.add(p);const a=fac(p+1n);if([...a].some(([q,j])=>ordinary(q)&&j!==1))throw Error("square");return {h:a.get(BigInt(b))||0,w:a.get(BigInt(g))||0,ch:[...a.keys()].filter(ordinary).map(tree)}}
   try{const rs=[...f.keys()].filter(ordinary).map(tree);const [a,d]=F([...seen]);if(a>=2n*d)return null;return rs}catch(e){return null}}
 for(const [a,e] of [[2,1],[6,1],[18,4]]){
   const N=pow(2,a)*pow(5,e);let fs=[];
   for(const [b,n] of [[2,a],[5,e]]){const ts=forestOf(pow(b,n)+1n,b);chk(ts!==null,"known E forest");cnt.actual_source_forests++;const vs=ts.flatMap(nodes);fs.push(...vs.map(t=>label(t,b,7-b)));for(let mask=1;mask<(1<<ts.length);mask++){const st=ts.filter((_,j)=>mask>>j&1),v=st.flatMap(nodes);cnt.actual_root_collections++;for(const marks of [[],v.slice(0,1),v.slice(0,3),v.filter(t=>t.w>0).slice(0,4)]){const t=checkForest(st,b,marks);chk((pow(b,n)+1n)%t.root===0n,"actual divisor");chk(gcd(t.root,10n)===1n,"ordinary");}}}
   chk(new Set(fs).size===fs.length,"disjoint known E");let Q=N*prod(fs),L=(pow(2,a)+1n)*(pow(5,e)+1n)*prod(fs.map(p=>p+1n));chk(L===2n*Q,"exact E");
 }
 const dot=(a,b)=>sum(a.map((x,i)=>x*b[i]));
 const matvec=(A,v)=>A.map(r=>dot(r,v));
 const identity=k=>Array.from({length:k},(_,i)=>Array.from({length:k},(_,j)=>+(i===j)));
 for(let r of examples){
   const k=r.k,g=7-r.b,U=identity(k),V=identity(k);
   for(let s=0;s<6;s++){let i=rnd(k),j=(i+1+rnd(k-1))%k,c=rnd(2)?1:-1;for(let l=0;l<k;l++)U[i][l]+=c*U[j][l];for(let l=0;l<k;l++)V[l][j]-=c*V[l][i]}
   chk(U.every((row,i)=>Array.from({length:k},(_,j)=>dot(row,V.map(x=>x[j]))).every((v,j)=>v===+(i===j))),"unimodular inverse");
   const w=r.mark.map(v=>v.w),t=matvec(U,w),terms=[];
   for(const [a,c] of r.p){let e=parse(a),f=V[0].map((_,i)=>dot(e,V.map(x=>x[i])));chk(dot(e,w)===dot(f,t),"exponent change");terms.push([f,c]);}
   cnt.transformations++;
   let slow=rnd(k+1),vals=terms.map(([f,c])=>[f.slice(slow),dot(f.slice(0,slow),t.slice(0,slow)),c]);
   let emin=Math.min(...vals.map(v=>v[1])),lo=Array.from({length:k-slow},(_,i)=>Math.min(0,...vals.map(v=>v[0][i])));
   let shift=-Math.min(0,emin),lhs=0n,rhs=0n;
   const shifts=lo.map(v=>-v),tot=shift+dot(shifts,t.slice(slow));
   let minEval=Math.min(0,...vals.map(([f,e])=>e+shift+dot(f.map((v,i)=>v+shifts[i]),t.slice(slow))),tot);
   for(const [f,e,c] of vals)lhs+=c*pow(g,e+shift+dot(f.map((v,i)=>v+shifts[i]),t.slice(slow))-minEval);
   rhs=r.root*pow(g,tot-minEval);chk(lhs===rhs,"Laurent evaluation and clearing");cnt.laurent_clearings++;
 }
 for(let k=1;k<=8;k++)for(let n=100;n<200;n++){
   const c=Array.from({length:k},(_,i)=>i+1),t=c.map((x,i)=>x*n+(i%3)-1),U=identity(k);
   for(let i=1;i<k;i++)U[i][0]=-c[i];
   const w=matvec(U,t);chk(w[0]===n-1&&w.slice(1).every((x,i)=>Math.abs(x)<=i+4),"slow lattice");cnt.slow_lattice_relations++;
 }
 return cnt;
}
const a=audit(),b=audit();if(JSON.stringify(a)!==JSON.stringify(b))throw Error('replay mismatch');console.log(JSON.stringify({counts:a,replayEqual:true},null,2));
