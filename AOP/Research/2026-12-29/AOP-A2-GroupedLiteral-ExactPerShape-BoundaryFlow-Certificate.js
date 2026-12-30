/* Exact per-shape A=2 grouped literal row-sign finite flow certificate.
   Actual rank only conditional on accepted source geometry and raw/moment gates.
   No tensor matrix, no shape sweep. BigInt capacities. */
function a2FlowCert(t0,P0,s0,E0,h0,e0,Glimit0=16n){
 const tB=BigInt(t0),P=BigInt(P0),s=BigInt(s0),E=BigInt(E0),h=BigInt(h0),e=BigInt(e0),Glimit=BigInt(Glimit0);
 if(tB<=P||P<2n||s<1n||E<1n||h<1n||e<0n||e>=E||h*s*P>tB*E+e)return null;
 if(tB>10000n)throw Error("explicit pool count cap");
 const t=Number(tB),p=Number(P),active=t;
 const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
 const D=h*s*P,ep=max(0n,D-tB*E),totalOrd=D-ep,db=totalOrd/tB,drem=Number(totalOrd%tB);
 function maxflow(colors,groups,j,dem){
   if(dem===0n)return {value:"0",edges:[]};
   const N=colors.length+groups.length+2,src=N-2,sink=N-1,adj=Array.from({length:N},()=>[]);
   function edge(u,v,c){const f={v,c,orig:c,rev:adj[v].length},back={v:u,c:0n,orig:0n,rev:adj[u].length};adj[u].push(f);adj[v].push(back);return f}
   const tracked=[];
   for(let i=0;i<colors.length;i++){edge(src,i,colors[i].cap);for(let k=0;k<groups.length;k++)if(!groups[k].chosen.includes(colors[i].k)){let f=edge(i,colors.length+k,dem);tracked.push([colors[i].k,groups[k].id,f]);}}
   for(let k=0;k<groups.length;k++)edge(colors.length+k,sink,s*groups[k].mult);
   let f0=0n;
   while(f0<dem){
    const lev=new Int32Array(N).fill(-1),q=[src];lev[src]=0;
    for(let i=0;i<q.length;i++)for(let f of adj[q[i]])if(f.c>0n&&lev[f.v]<0){lev[f.v]=lev[q[i]]+1;q.push(f.v)}
    if(lev[sink]<0)break;
    const it=new Int32Array(N);
    function dfs(u,a){if(u===sink)return a;for(;it[u]<adj[u].length;it[u]++){let f=adj[u][it[u]];if(f.c===0n||lev[f.v]!==lev[u]+1)continue;
      let b=dfs(f.v,min(a,f.c));if(b>0n){f.c-=b;adj[f.v][f.rev].c+=b;return b;}}
      return 0n}
    while(f0<dem){let z=dfs(src,dem-f0);if(z===0n)break;f0+=z;}
   }
   if(f0<dem)return null;
   return {value:String(f0),edges:tracked.filter(x=>x[2].orig>x[2].c).map(([color,pool,f])=>({color,pool,amount:String(f.orig-f.c)}))};
 }
 function attempt(G,a0){
   let ng=h-G-a0;if(ng<0n)return null;
   const mult=[Array(t).fill(ng/tB),Array(t).fill(a0/tB)];let pointer=0;
   for(const [kind,rem,len] of [[0,ng%tB,p],[1,a0%tB,p-1]])for(let j=0n;j<rem;j++){mult[kind][pointer]++;pointer=(pointer+len)%t}
   const pools=[],degrees=Array(t+1).fill(0n);
   for(let kind=0;kind<=1;kind++)for(let start=0;start<t;start++)if(mult[kind][start]>0n){
     let chosen=Array.from({length:p-kind},(_,i)=>(start+i)%t);
     if(kind===1)chosen.push(active);
     let g={id:pools.length,kind,start,chosen,mult:mult[kind][start]};pools.push(g);for(let k of chosen)degrees[k]+=g.mult;
   }
   const order=Array.from({length:t},(_,k)=>k).sort((a,b)=>degrees[a]>degrees[b]?-1:degrees[a]<degrees[b]?1:a-b);
   const effective=Array(t+1).fill(db);for(let i=0;i<drem;i++)effective[order[i]]++;effective[active]=ep;
   if(effective.some((x,j)=>x>(j===active?e:E)))return null;
   const rem=effective.map((x,j)=>x-s*degrees[j]);
   if(rem.some(x=>x<0n||x>s*G)||rem.reduce((a,b)=>a+b,0n)!==G*s*P||G*s*P>E)return null;
   const bulk=E-G*s*P,flows=[];
   for(let j=0;j<=t;j++){
     const dem=max(0n,s*degrees[j]-bulk);
     const f=maxflow(rem.map((cap,k)=>({k,cap})).filter(x=>x.k!==j&&x.cap>0n),pools.filter(g=>g.chosen.includes(j)),j,dem);
     if(!f)return null;flows.push({donor:j,demand:String(dem),...f});
   }
   return {G:String(G),a0:String(a0),effective:effective.map(String),degrees:degrees.map(String),residuals:rem.map(String),bulk:String(bulk),pools:pools.map(g=>({...g,mult:String(g.mult)})),flows};
 }
 const cap=min(min(h,E/(s*P)),Glimit);
 for(let G=1n;G<=cap;G++){
   const m=min(h-G,ep/s),tests=new Set([m,0n,max(0n,m-1n),max(0n,m-2n),max(0n,m-3n)]);
   for(let a0 of tests){let ans=attempt(G,a0);if(ans)return ans;}
 }
 return null;
}
