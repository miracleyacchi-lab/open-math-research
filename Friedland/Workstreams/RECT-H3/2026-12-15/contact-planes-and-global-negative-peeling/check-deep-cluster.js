// Run with node; exact small integer regression of cluster budgets and assignments only.
const cases=[[21,376,377,10],[21,377,378,10],[21,407,408,10],[21,410,411,10],[21,412,413,10],[21,415,416,10],[21,417,418,10],[21,521,536,10],[21,530,546,10],[21,531,547,10],[21,533,549,10],[21,617,618,10]];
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
 const L=a+b-2,r=Math.ceil(a*b*c/(L+c)),E=a*b-r,W=s*(s-1),Y=E-s*L,
 h=Math.floor(L/Y),A=L-h*Y,n=Math.ceil(c*Y/L),z=c-h*n;
 assert(4<=a && a<=b && b<c && c<(a-1)*(b-1) && s>=10 &&
   Y>=W && h>=2 && A<=(h-1)*W && L-2*Y>2*W && n<=r-s*c);
 const N0=r-(2*h+5)*s-Math.ceil(Y*s/W)-6;
 assert(N0>=4*a-6 && N0>L+2*a*h+b && s*L-4*s*s+2*s-Y>=L+h+2);
 if(z<=0){assert(n<=c && h*Y<=L);return [Y,h,A,n,'cycle'];}
 const id=range(n),who=[],D=[],ep=[],odd=[];
 for(const j of id){
   const k=h+(j<z?1:0),C=k*(Y+W)-L,w=who.length;
   const P=j<z?range(k).map(i=>i===0?W+Y-A:W)
    :range(k).map(i=>i===0?W+C%W:i<Math.floor(C/W)?W:0);
   assert(P.every(x=>x===0||(x>=W && x<=Y+W)) && P.reduce((x,y)=>x+y,0)===C);
   for(const p of P){D.push(p);who.push(j);}
   if(C%2){ep[j]=w; odd.push(j);}
 }
 if(odd.length%2)D[ep[odd.pop()]]++;
 for(const j of odd)D[ep[j]]-=3;
 const d=odd.length/2,order=d<=2?id.filter(i=>!odd.includes(i)).concat(odd):id;
 const length=order.flatMap(j=>range(c).filter(i=>who[i]===j && D[i]));
 const tiles=[],visited=new Set();let pos=0,left=d;
 for(let q=0;q<c;q++){
   const j=who[length[pos]],short=left>0 && pos<length.length && !visited.has(j);
   visited.add(j);
   if(short)left--;
   let cap=W-(short?6:0);
   const rec=[];
   while(cap>0 && pos<length.length){
     const i=length[pos],u=Math.min(cap,D[i]);rec.push(i);
     if(rec.length===1){
       const sums=new Set([0]);
       for(let p=1;p<s;p++)if(p!==3||!short)for(const x of [...sums])sums.add(x+p);
       assert(sums.has(u/2));
     }
     cap-=u;D[i]-=u;if(!D[i])pos++;
   }
   assert(rec.length<=2);
   tiles.push({rec,short,pair:[]});
 }
 assert(pos===length.length && !left);
 const st=tiles.filter(t=>t.short),mate=Array(n).fill(-1);
 const key=match(2*d,(x,y)=>!st[Math.floor(x/2)].rec.map(i=>who[i]).includes(odd[y]));
 for(let j=0;j<d;j++){
   const p=odd[key[2*j]],q=odd[key[2*j+1]];
   mate[p]=q;mate[q]=p;st[j].pair=[p,q];
 }
 match(c,(x,y)=>{
   const {rec,pair}=tiles[x];
   if(pair.includes(who[y])||rec.includes(y))return false;
   return !rec.some(i=>mate[who[i]]>=0 && (ep[who[i]]===y||ep[mate[who[i]]]===y));
 });
 return [Y,h,A,n,d];
}
console.log('a b c s | Y h A clusters bridges');
for(const x of cases)console.log(x.join(' ')+' | '+solve(...x).join(' '));
console.log('PASS '+cases.length+' deep cluster cases beyond J-R <= (q+1)W');
