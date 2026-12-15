// Run with node. Only finite integer packing, assignment and bound regressions.
// Does not verify the geometric theorem or a full tangent determinant.
const cases=[[14,59,60,6],[14,64,66,6],[14,65,67,6],[14,80,81,6],[14,87,88,6],[14,88,89,6],[14,92,93,6],[14,93,95,6],[14,127,139,6],[14,133,134,6],[14,137,139,6],[14,142,144,6],[14,143,145,6],[14,149,151,6],[14,170,171,6],[15,76,89,6],[15,88,101,6],[15,90,103,6],[23,111,264,6],[23,123,288,6],[23,141,324,6],[23,150,342,6],[25,81,208,6],[26,195,438,7],[31,135,328,8]];
const assert=x=>{if(!x) throw Error('check failed')};
const range=n=>Array.from({length:n},(_,j)=>j);
function match(n,ok){
  const to=Array(n).fill(-1);
  function go(x,seen){
    for(let z=0;z<2;z++)for(let y=0;y<n;y++){
      if(seen[y] || ((to[y]>=0)!==Boolean(z)) || !ok(x,y))continue;
      seen[y]=true;
      if(z===0||go(to[y],seen)){to[y]=x;return true;}
    }
    return false;
  }
  for(let x=0;x<n;x++) assert(go(x,[]));
  const ans=Array(n); to.forEach((x,y)=>{assert(ok(x,y)); ans[x]=y;});
  return ans;
}
function solve(a,b,c,s){
  const t=s+1,L=a+b-2,r=Math.ceil(a*b*c/(L+c)),E=a*b-r,
    J=t*L-E,W=s*(s-1),H=J-W,q=Math.floor(L/J),R=L%J,
    delta=J-s*t,surplus=r*L-c*E,u=t*c-r,v=c-u,k=Math.ceil(u*R/J);
  assert(4<=a && a<=b && b<c && c<(a-1)*(b-1) && s>=6 &&
    t<=a && E>s*L && delta>0 && R>0 && J-R<=q*W && v<q*u);
  const target=range(u),ell=target.map(i=>i<k?q:q-1);
  const parent=Array(c).fill(-1);
  let hi=u;
  for(const i of target)for(let n=0;n<ell[i];n++)parent[hi++]=i;
  assert(hi<=c);
  const D=ell.map(l=>L-(l+1)*H),odd=target.filter(i=>D[i]%2);
  if(odd.length%2) D[odd.pop()]++;
  for(const i of odd) D[i]-=3;
  const d=odd.length/2,ends=new Set(odd);
  const order=d<=2?target.filter(i=>!ends.has(i)).concat(odd):target;
  assert(D.every(x=>x>=W-2 && x%2===0));
  let pos=0,left=d;
  const seen=new Set(),tiles=[],cnt=Array(u).fill(0);
  const remain=D.slice();
  for(let z=0;z<c;z++){
    const short=left>0 && pos<u && !seen.has(pos);
    if(short)left--;
    seen.add(pos);
    let capacity=W-(short?6:0);
    const rec=[], takes=[];
    while(capacity>0 && pos<u){
      const i=order[pos], take=Math.min(capacity,remain[i]);
      rec.push(i); takes.push(take); cnt[i]++;
      if(rec.length===1){
        const sums=new Set([0]);
        for(let p=1;p<s;p++)if(!short||p!==3)
          for(const y of [...sums])sums.add(y+p);
        assert(take%2===0 && sums.has(take/2));
      }
      capacity-=take; remain[i]-=take;
      if(!remain[i])pos++;
    }
    assert(rec.length<=2);
    tiles.push({short,rec,takes,pair:[]});
  }
  assert(!left && pos===u && cnt.every(x=>(x-q-2)*W<=R+3));
  const st=tiles.filter(x=>x.short);
  const owner=match(2*d,(x,y)=>!st[Math.floor(x/2)].rec.includes(odd[y]));
  const partner=Array(u).fill(-1);
  for(let j=0;j<d;j++){
    const p=odd[owner[2*j]],z=odd[owner[2*j+1]];
    partner[p]=z;partner[z]=p;
    st[j].pair=[p,z];
  }
  const matching=match(c,(x,y)=>{
    const {rec,pair}=tiles[x];
    if(y<u && rec.some(i=>y===i || partner[i]===y))return false;
    return !pair.includes(y<u?y:parent[y]);
  });
  for(const i of target){
    const l=ell[i],n=s+l*t+cnt[i]*s+(partner[i]<0?0:5),N=r-n,B0=n-s;
    if(a>=3*s+2)assert(B0<=2*(b-s));else assert(B0<=b-s);
    assert(N>=Math.max(4*a-6,2*b+2));
    for(let h=2;h<=l;h++)
      assert(N-l*delta+(h-2)*delta-h*(2*(a-t)-1)-(b-2*t)>0);
  }
  const groups=[];let f=0;for(let z=0;z<c;z++){const size=z<u?s:t;groups.push(range(size).map(j=>j+f));f+=size;}
  assert(f===r);
  const routes=range(u).map(()=>[]),bridge=range(u).map(()=>null);
  function pick(ws,need){
    if(need===0) return [];
    if(ws.length===0) return null;
    const [x,...tail]=ws;
    return pick(tail,need)??(x<=need?((y)=>y===null?null:[x,...y])(pick(tail,need-x)):null);
  }
  tiles.forEach((o,i)=>{
    const g=matching[i],ws=range(s-1).map(j=>j+1).filter(j=>!o.short||j!==3);
    if(o.rec.length){
      const first=pick(ws,o.takes[0]/2);assert(first!==null);
      for(const w of first)routes[o.rec[0]].push([g,w]);
      if(o.rec.length===2)for(const w of ws)if(!first.includes(w))routes[o.rec[1]].push([g,w]);
    }
    if(o.short){
      const [P,Q]=o.pair;
      bridge[P]={g,P,Q};bridge[Q]=bridge[P];
    }
  });
  const chosen=target.find(i=>bridge[i]!==null&&ell[i]>=1);
  assert(chosen!==undefined);
  return {a,b,c,s,r,E,u,J,groups,ell,parent,routes,bridge,chosen};
}

const result=solve(...cases[0]);if(process.argv.includes("--partner")){const d=result.bridge[result.chosen];result.chosen=(d.P===result.chosen?d.Q:d.P);}console.log(JSON.stringify(result));
