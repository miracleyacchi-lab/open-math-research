// Exact direct positive-witness attempt for AppendixR.Plans.checkPlan (candidate only).
const fs=require('fs'),F=require('./CandidateR2Functions.js'),{scanV}=F;
const sub=(x,y)=>Math.max(x-y,0),div=(x,y)=>y?Math.floor(x/y):0,ceil=(x,y)=>y?Math.ceil(x/y):0;
function verify(a,b,c,r,e,j,t,q,p,U,V){
 const L=a+b-2,m=a-j-1,d=q[0],s=x=>x.reduce((a,b)=>a+b,0);
 if(!(r===ceil(a*b*c,L+c)&&e===a*b-r&&a>=7&&a<=b&&L+5<=c&&L<=e&&2<=j&&j+1<a&&2*(j+1)-3+j<=L&&e+j+2<=r&&e<=(j+1)*(L-j)&&t<=j&&e<=(t+1)*(L-t)&&scanV(L,e,c,r,j,t)))return false;
 if(!(b>0&&s(q)===e+j+1&&j*j<=s(p)&&q.length===b&&p.length===b&&U.length===b&&V.length===b))return false;
 for(let i=0;i<b;i++){
  let u=U[i].length,v=V[i].length;
  if(!(q[i]>0&&q[i]<=d&&new Set([...U[i],...V[i]]).size===u+v&&[...U[i],...V[i]].every(t=>0<=t&&t<m)))return false;
  if(i===0){if(p[i]||u||v)return false;}else if(!(p[i]+v<=q[i]&&p[i]<=j&&p[i]+u+v+d<=a&&p[i]+u+v+1+sub(j+1+v,q[i])*sub(d,1)<=a))return false;
 }
 for(let l=0;l<m;l++){let u=U.reduce((s,x)=>s+Number(x.includes(l)),0),v=V.reduce((s,x)=>s+Number(x.includes(l)),0);if(d*sub(j,v)>u)return false;}
 return true;
}
function maxFlow(n,m,src,target,links){let N=n+m+2,s=N-2,t=N-1,g=Array.from({length:N},()=>[]);function edge(i,j,c){let p=[j,c,g[j].length],q=[i,0,g[i].length];g[i].push(p);g[j].push(q)}for(let i=0;i<n;i++){edge(s,i,src[i]);for(let j of links[i])edge(i,n+j,1)}for(let j=0;j<m;j++)edge(n+j,t,target[j]);let total=0;while(true){let lev=Array(N).fill(-1),q=[s];lev[s]=0;for(let k=0;k<q.length;k++)for(let v of g[q[k]])if(v[1]>0&&lev[v[0]]<0){lev[v[0]]=lev[q[k]]+1;q.push(v[0]);}if(lev[t]<0)break;let it=Array(N).fill(0);function dfs(i,w){if(i===t)return w;for(;it[i]<g[i].length;it[i]++){let p=g[i][it[i]],j=p[0];if(p[1]>0&&lev[j]===lev[i]+1){let a=dfs(j,Math.min(w,p[1]));if(a){p[1]-=a;g[j][p[2]][1]+=a;return a}}}return 0}let x;while((x=dfs(s,1000000000)))total+=x;}
 return total===target.reduce((s,x)=>s+x,0)?g.slice(0,n).map((v,i)=>v.filter(e=>n<=e[0]&&e[0]<n+m&&e[1]===0).map(e=>e[0]-n)):null;
}
function row(a,j,d,q,p){const m=a-j-1;let best=null;
 for(let v=0;v<=Math.min(q-p,m);v++){
  let u=Math.min(m-v,a-d-p-v,a-1-p-v-sub(j+1+v,q)*sub(d,1));
  if(u<0)continue;let score=u+d*v;if(!best||score>best.score||score===best.score&&u>best.u)best={u,v,score};
 }return best}
function attempt(a,b,c,r,e,j,t,d,mode){
 const m=a-j-1,n=b-1,S=e+j+1-d;if(S<n||S>n*d||d>255)return null;
 const qlo=div(S,n),qb=S%n,plo=div(j*j,n),pb=(j*j)%n;
 let q=[d],p=[0];for(let i=0;i<n;i++){q.push(qlo+Number(i<qb));p.push(plo+Number(mode===0?i<pb:mode===1?i>=n-pb:((i+Math.floor(n/2))%n)<pb));}
 let rs=q.slice(1).map((x,i)=>row(a,j,d,x,p[i+1]));if(rs.some(x=>!x))return null;
 if(rs.reduce((s,x)=>s+x.score,0)<m*d*j)return null;
 // V consecutive balanced cyclic positions; U exact maxflow into genuine complement.
 let V=[[]],pos=0;for(let z of rs){V.push(Array.from({length:z.v},(_,i)=>(pos+i)%m));pos=(pos+z.v)%m;}
 let vc=Array(m).fill(0);for(let vs of V)for(let z of vs)vc[z]++;
 let U=maxFlow(b,m,[0,...rs.map(z=>z.u)],vc.map(x=>d*sub(j,x)),V.map(v=>Array.from({length:m},(_,i)=>i).filter(x=>!v.includes(x))));
 if(!U||!verify(a,b,c,r,e,j,t,q,p,U,V))return null;
 let byte=v=>v.reduce((x,z,i)=>x+(BigInt(z)<<(8n*BigInt(i))),0n).toString();let flag=v=>v.reduce((x,z,i)=>x+z.reduce((a,k)=>a+(1n<<BigInt(m*i+k)),0n),0n).toString();
 return {a,b,c,r,e,j,t,d,mode,q,p,U,V,codes:[byte(q),byte(p),flag(U),flag(V)]};
}
function getPlan(v){let [a,b,c,r,e]=v,L=a+b-2;let found=false;
 for(let j=2;j+1<a;j++){if(!(e+j+2<=r&&e<=(j+1)*(L-j)&&2*(j+1)-3+j<=L))continue;
  let t=0;while(t<=j&&e>(t+1)*(L-t))t++;if(t>j||!scanV(L,e,c,r,j,t))continue;found=true;
  for(let d=ceil(e+j+1,b);d<=Math.min(a,ceil(e+j+1,b)+5);d++)for(let mode=0;mode<3;mode++){let w=attempt(a,b,c,r,e,j,t,d,mode);if(w)return w;}
 }return found?false:null;
}
if(require.main===module){
 let file=process.argv[2]||'/tmp/h3-dot-fb-window/CandidateR2.json',rows=JSON.parse(fs.readFileSync(file)),st=Date.now(),stride=Number(process.argv[3]||997),plan=[],cnt={pass:0,eligible:0,blocked:0};
 let chosen=[[25,25,125,452,173],[25,25,124,451,174],[27,27,154,545,184],...rows.filter((x,i)=>i%stride===0)];for(let v of chosen){let z=getPlan(v);if(z){plan.push(z);cnt.pass++;if(plan.length<=10)console.log('PASS',z.a,z.b,z.c,z.r,z.e,z.j,z.t,z.d);}else if(z===false)cnt.eligible++;else cnt.blocked++;}
 fs.writeFileSync('/tmp/h3-dot-fb-window/PlanWitnessPilot.json',JSON.stringify(plan));console.log({tested:chosen.length,cnt,ms:Date.now()-st});
}
function eligible(v){let [a,b,c,r,e]=v,L=a+b-2,ans=[];for(let j=2;j+1<a;j++){if(!(e+j+2<=r&&e<=(j+1)*(L-j)&&2*(j+1)-3+j<=L))continue;let t=0;while(t<=j&&e>(t+1)*(L-t))t++;if(t<=j&&scanV(L,e,c,r,j,t))ans.push([j,t]);}return ans;}
function fromRows(v,j,t,d,rows){let [a,b,c,r,e]=v,m=a-j-1;let q=[d,...rows.map(x=>x[0])],p=[0,...rows.map(x=>x[1])],V=[[]],pos=0;for(let z of rows){V.push(Array.from({length:z[3]},(_,i)=>(pos+i)%m));pos=(pos+z[3])%m;}let vc=Array(m).fill(0);for(let vs of V)for(let z of vs)vc[z]++;let U=maxFlow(b,m,[0,...rows.map(z=>z[2])],vc.map(x=>d*sub(j,x)),V.map(v=>Array.from({length:m},(_,i)=>i).filter(x=>!v.includes(x))));if(!U||!verify(a,b,c,r,e,j,t,q,p,U,V))return null;let byte=v=>v.reduce((x,z,i)=>x+(BigInt(z)<<(8n*BigInt(i))),0n).toString(),flag=v=>v.reduce((x,z,i)=>x+z.reduce((a,k)=>a+(1n<<BigInt(m*i+k)),0n),0n).toString();return {a,b,c,r,e,j,t,d,q,p,U,V,codes:[byte(q),byte(p),flag(U),flag(V)]};}
module.exports={getPlan,attempt,verify,eligible,fromRows};
