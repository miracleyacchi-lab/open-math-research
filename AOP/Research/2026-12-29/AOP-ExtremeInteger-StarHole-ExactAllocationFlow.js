
/* Exact finite combinatorial flow for extreme protected F holes.
   Arithmetic allocation only, no tensor rank. Consumes actual star and G repair. */
function extremeStarFlow(t,A,sp,D){
 if(![t,A,sp,D].every(Number.isSafeInteger)||t<2||A<3||sp<1||sp>=A-1||D<2)throw Error("parameters");
 const mod=(x,m)=>(x%m+m)%m,h=A-1-sp,J=A*h,ell=t*(A-1)-sp,e=A*ell,u=e/t;
 if(!Number.isInteger(u))return {ok:false,reason:"nonintegral"};
 const pieces=[],P=new Map();let n=0;
 for(let i=0;i<A;i++)for(let j=0;j<t;j++)for(let off=1;off<A;off++){
   if(j===0&&off<=sp)continue;
   let dest=Math.floor(n++/u),key=i+","+j+","+dest;
   let p=P.get(key);if(!p){p={i,j,dest,k:[]};P.set(key,p);pieces.push(p)}
   p.k.push(mod(i-off,A));
 }
 if(n!==e)throw Error("edge count");
 const counters=new Map();
 for(let p of pieces){let key=p.j+","+p.dest;p.delta=(counters.get(key)||0)+1;counters.set(key,p.delta);if(p.delta>=D)return {ok:false,reason:"star offset",needed:p.delta+1}}
 const holes=new Map(),baseline=new Map();
 for(let alpha=0;alpha<D;alpha++)for(let p of pieces){
   if(p.j!==0)continue;
   let beta=(alpha+p.delta)%D,l=beta*t+p.dest,key=alpha+","+l;
   if(alpha===0){holes.set(l,(holes.get(l)||0)+p.k.length);continue}
   if(baseline.has(key))throw Error("star collision");baseline.set(key,p.i);
 }
 if(Array.from(holes.values()).reduce((x,y)=>x+y,0)!==J)throw Error("hole count");
 // Dinic
 let adj=[];function node(){adj.push([]);return adj.length-1}
 let source=node(),sink=node(),rows=new Map(),edgeNodes=[],holeNodes=[];
 function add(a,b,cap){let E={to:b,rev:adj[b].length,cap,orig:cap};adj[a].push(E);adj[b].push({to:a,rev:adj[a].length-1,cap:0,orig:0});return E}
 for(let al=1;al<D;al++)for(let k=0;k<A;k++){let z=node();rows.set(al+","+k,z);add(z,sink,1)}
 for(let [l,count] of holes){
   let z=node();holeNodes.push([l,z]);add(source,z,count);
   let beta=Math.floor(l/t);
   for(let al=1;al<D;al++)if(al!==beta){
     let key=al+","+l,i=baseline.get(key),en=node();add(z,en,i===undefined?1:sp);
     let eInfo={alpha:al,l,i,rows:[]};edgeNodes.push(eInfo);
     for(let k=0;k<A;k++)if(i===undefined||mod(i-k,A)>=1&&mod(i-k,A)<=sp){let edge=add(en,rows.get(al+","+k),1);eInfo.rows.push({k,edge})}
   }
 }
 function maxflow(){let total=0;
  for(;;){let lev=Array(adj.length).fill(-1),q=[source];lev[source]=0;for(let i=0;i<q.length;i++)for(let e of adj[q[i]])if(e.cap>0&&lev[e.to]<0){lev[e.to]=lev[q[i]]+1;q.push(e.to)}
   if(lev[sink]<0)return total;
   let at=Array(adj.length).fill(0);
   function dfs(v,f){if(v===sink)return f;for(;at[v]<adj[v].length;at[v]++){let e=adj[v][at[v]];if(e.cap<=0||lev[e.to]!==lev[v]+1)continue;let x=dfs(e.to,Math.min(f,e.cap));if(x){e.cap-=x;adj[e.to][e.rev].cap+=x;return x}}return 0}
   for(;;){let f=dfs(source,J);if(!f)break;total+=f}
 }
 }
 let got=maxflow();if(got!==J)return {ok:false,reason:"hole-flow",matched:got,J};
 let assignment=[];for(let E of edgeNodes)for(let R of E.rows)if(R.edge.orig-R.edge.cap===1){
   let i=E.i===undefined?mod(R.k+1,A):E.i;if(mod(i-R.k,A)<1||mod(i-R.k,A)>sp)throw Error("not ordinary");
   assignment.push({alpha:E.alpha,l:E.l,i,k:R.k,j:0});
 }
 if(assignment.length!==J)throw Error("assignment count");
 return {ok:true,t,A,sp,D,h,J,e,u,pieces,holes:Array.from(holes.entries()),assignment};
}
