/*
Original V24 h=3 native cells: actual integer supply/demand max flow and
original Lemma7.34 packet weight colors.  Positive packet plans are numeric
mathematical witnesses, not a replacement for the physical Lean theorem.
No new rank computation.
*/
const fs=require('fs'),path=require('path'),dir=__dirname;
const src=fs.readFileSync(path.join(dir,'Flow38VariablePackets.js'),'utf8');
const {coverage,whole}=new Function(src.slice(src.indexOf('const memo='),src.indexOf('let rows=[]'))+';return {coverage,whole};')();
let D=fs.readFileSync(path.join(dir,'FA-Hall738-paper-candidates.tsv'),'utf8').trim().split('\n').slice(1).map(l=>JSON.parse(l.split('\t').at(-1))).filter(p=>p.h===3&&p.nativeCells);
function flow(p){
 const{a,s,h,S,Z}=p,src=2*a,sink=src+1,cap=Array.from({length:2*a+2},()=>Array(2*a+2).fill(0));
 for(let i=0;i<a;i++){cap[src][i]=S[i];cap[a+i][sink]=Z[i];for(let j=0;j<h;j++)cap[i][a+(i+s+j)%a]=S[i]}
 let res=cap.map(x=>x.slice()),total=0;
 while(true){let parent=Array(res.length).fill(-1),queue=[src];parent[src]=src;
  for(let pos=0;pos<queue.length&&parent[sink]<0;pos++){let u=queue[pos];for(let v=0;v<res.length;v++)if(parent[v]<0&&res[u][v]>0){parent[v]=u;queue.push(v);if(v===sink)break}}
  if(parent[sink]<0)break;let amt=1e9;
  for(let v=sink;v!==src;v=parent[v])amt=Math.min(amt,res[parent[v]][v]);
  for(let v=sink;v!==src;v=parent[v]){res[parent[v]][v]-=amt;res[v][parent[v]]+=amt}
  total+=amt;
 }
 if(total!==S.reduce((a,b)=>a+b,0))throw Error('Hall full flow false');
 const F=S.map((_,i)=>Array.from({length:h},(_,j)=>cap[i][a+(i+s+j)%a]-res[i][a+(i+s+j)%a]));
 if(F.some((r,i)=>r.some(x=>x<0)||r.reduce((a,b)=>a+b,0)!==S[i]))throw Error('source balance');
 for(let g=0;g<a;g++)if(F.reduce((z,row,i)=>z+row.reduce((t,v,j)=>t+((i+s+j)%a===g?v:0),0),0)!==Z[g])throw Error('target balance');
 return F;
}
const mem=new Map();
function weights(d,p,q){const k=p-q;return [...Array.from({length:d},(_,j)=>k+d+1-2*(j+1)),...Array.from({length:q},(_,j)=>d+q+1-2*(j+1))]}
function colorDP(w){
 let T=w.reduce((a,b)=>a+b,0),m=(1n<<BigInt(T+1))-1n;
 let u=Array(T+1).fill(0n);u[0]=1n;let layers=[u];
 for(let z of w){let v=u.map((x,i)=>(x|((x<<BigInt(z))&m)|(i>=z?u[i-z]:0n)));layers.push(v);u=v}
 return layers;
}
function get3(d,p,q,x,y){
 let k=[d,p,q].join(','),ww=weights(d,p,q),L=mem.get(k);
 if(!L){L=colorDP(ww);if(mem.size>=300)mem.clear();mem.set(k,L)}
 let bit=(v,x,y)=>x>=0&&y>=0&&x<v.length&&((v[x]>>BigInt(y))&1n)===1n;
 if(!bit(L.at(-1),x,y))return null;
 let color=Array(ww.length).fill(2);
 for(let i=ww.length-1;i>=0;i--){
   if(bit(L[i],x,y)){color[i]=2;continue}
   if(bit(L[i],x,y-ww[i])){color[i]=1;y-=ww[i];continue}
   if(bit(L[i],x-ww[i],y)){color[i]=0;x-=ww[i];continue}
   throw Error('bad triple reconstruction');
 }
 if(x||y)throw Error('nonzero triple trace');return {p,k:p-q,q,color,weights:ww};
}
function payload2(M,d,lA,lB,y,ia,ib){
 const v=coverage(M,d,lA,lB)[y];if(v===null)return null;
 let ordinary=[{target:ia,lengths:v.A},{target:ib,lengths:v.B}],special=[];
 if(v.special){let s=v.special,target=[],m=BigInt(s.mask);for(let i=0;i<s.weights.length;i++)target.push((m>>BigInt(i)&1n)?ib:ia);special.push({...s,target})}
 return {ordinary,special};
}
function local(M,d,ells,dem){
 let indices=[0,1,2].filter(i=>dem[i]>0),W=ells.map(l=>whole(M,d,l));
 if(dem.every((x,i)=>x%d===0&&W[i][x/d]!==null))return {kind:'pure',ordinary:dem.map((x,i)=>({target:i,lengths:W[i][x/d]})),special:[]};
 if(indices.length===2){
  let [i,j]=indices,v=payload2(M,d,ells[i],ells[j],dem[j],i,j);
  if(v)return {kind:'two',...v};
 }
 // One variable group, arbitrary three actual target labels.
 for(let p=d+2;p<=Math.min(M,...ells);p++){
  let m=M-p;
  for(let u=0;u<=Math.min(m,Math.floor(dem[0]/d));u++)if(W[0][u]!==null)
   for(let v=0;v<=Math.min(m-u,Math.floor(dem[1]/d));v++)if(W[1][v]!==null){
    let w=m-u-v;if(w*d>dem[2]||W[2][w]===null)continue;
    let X=dem[0]-d*u,Y=dem[1]-d*v;
    for(let q=0;q<=Math.min(d,p-d-1);q++){
     let c=get3(d,p,q,X,Y);if(c)return {kind:'three_one',ordinary:[0,1,2].map((i)=>({target:i,lengths:W[i][[u,v,w][i]]})),special:[{...c,target:c.color}]}
    }
   }
 }
 // Two split groups: one can settle the entire quota of one actual receiver;
 // the other uses the exact remaining two. Pure groups may be included in
 // either subgroup by payload2.
 for(let i of indices)for(let j of [0,1,2])if(i!==j){
   let k=[0,1,2].find(x=>x!==i&&x!==j);
   for(let p=d+1;p<=M-d-1;p++){
    let y=d*p-dem[i];if(y<0||y>dem[j])continue;
    let x=payload2(p,d,ells[i],ells[j],y,i,j);if(!x)continue;
    let z=payload2(M-p,d,ells[j],ells[k],dem[k],j,k);if(!z)continue;
    return {kind:'three_two',ordinary:x.ordinary.concat(z.ordinary),special:x.special.concat(z.special)};
   }
 }
 return null;
}
function verify(M,d,ells,dem,x){
 let m=0,tot=[0,0,0];
 for(let z of x.ordinary)for(let p of z.lengths){if(p<d+1||p>ells[z.target])throw Error('bad ordinary');m+=p;tot[z.target]+=d*p}
 for(let z of x.special){
  if(z.k+z.q!==z.p||z.k<d+1||z.q>d||z.p<d+2)throw Error('bad special size');
  if(z.weights.length!==z.target.length||z.weights.join(',')!==weights(d,z.p,z.q).join(','))throw Error('weight mismatch');
  m+=z.p;for(let i=0;i<z.weights.length;i++){let t=z.target[i];if(z.p>ells[t])throw Error('ell');tot[t]+=z.weights[i]}
 }
 if(m!==M||tot.some((x,i)=>x!==dem[i]))throw Error('owner totals');
}
let rows=[],left=[],cnt={},failedShapes=[],st=Date.now();
for(let p of D){
 const{a,b,c,r,s,M,d,ell}=p,F=flow(p),plans=[],fail=[];
 for(let i=0;i<a;i++){
  let dest=[0,1,2].map(j=>(i+s+j)%a),ells=dest.map(g=>ell[g]),dem=F[i];
  let x=local(M[i],d[i],ells,dem);
  if(!x){fail.push({owner:i,M:M[i],d:d[i],ells,dem});continue}
  verify(M[i],d[i],ells,dem,x);cnt[x.kind]=(cnt[x.kind]||0)+1;plans.push({owner:i,M:M[i],d:d[i],dest,ells,dem,...x});
 }
 if(fail.length){left.push([a,b,c,r,s]);failedShapes.push({a,b,c,r,s,fail});continue}
 rows.push([a,b,c,r,s,JSON.stringify(plans)].join('\t'))
}
fs.writeFileSync(path.join(dir,'FA-HallThree-packets.tsv'),'a\tb\tc\tr\ts\townerPlans\n'+rows.join('\n')+'\n');
fs.writeFileSync(path.join(dir,'FA-HallThree-left.json'),JSON.stringify(failedShapes));
console.log(JSON.stringify({n:D.length,positive:rows.length,left:left.length,ownerPlanKinds:cnt,failedShapes:failedShapes.slice(0,5),seconds:(Date.now()-st)/1000},null,2));
