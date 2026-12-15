"use strict";
const {boundedCandidates}=require("./bounded-filter.js");
function solve(a,b,c,r,t,mode=0,verbose=false){
 const L=a+b-2,E=a*b-r,d=E-t*(L-t+1),sigma=r*L-c*E;
 if(d<0||d>t*(t-1)||a<2*t+1||r<L+1||t<2||c<3)return false;
 let n=t*c-r;
 if(n<=0)return true;
 let u=Math.floor(n/(t-1)),q=n%(t-1),v=c-u-(q?1:0);
 if(v<4)return false;
 let sizes=Array(v).fill(t).concat(q?[t-q]:[], Array(u).fill(1));
 const D=sizes.map(s=>E-s*(L-s+1));
 let odd=[],big=[];
 for(let i=0;i<c;i++)if(D[i]%2)(i<v?big:odd).push(i);
 let num=Math.max(0,(odd.length+big.length-sigma)/2); if(!Number.isInteger(num))throw Error("sigma");
 let mate=Array(c).fill(-1),slots=[];
 function pair(i,j){mate[i]=j;mate[j]=i;slots.push([i,j]);num--}
 if(!(mode&1))while(odd.length>=2&&num)pair(odd.pop(),odd.pop());
 let half=Math.floor(big.length/2);for(let i=0;i<half&&num;i++)pair(big[i],big[i+half]);
 while(odd.length>=2&&num)pair(odd.pop(),odd.pop());
 if(num)pair(odd.pop(),big[2*half]);
 if(num||mate.some(x=>x===undefined))throw Error("pair");
 let bins=D.map((z,i)=>Math.floor((z+(mate[i]<0?1:0))/2));
 let allowed=Array(c).fill(t-1);
 for(let i=v;i<c;i++){
    let s=sizes[i],A=a-s,B=b-s,e=2*bins[i];
    let l=t;
    for(;l>=2;l--){
       let ok=true;
       for(let h=2;h<=Math.min(2*l-2,A);h++){
        const loss=Math.floor((2*l-h)**2/4)*e;
        if(loss>((A-h)*(B-h)-(h==2&&mate[i]>=0?1:0))*l*(l-1)){ok=false;break}
       }
       if(ok)break;
    }
    if(l<2)return false;
    allowed[i]=l-1;
 }
 let stars=Array.from({length:c},(_,j)=>Array(sizes[j]).fill(-1));
 for(let i=0;i<v;i++){
    let j=(i+1)%v,need=bins[i];
    if(mate[i]===j)return false;
    for(let h=t-1;h>0;h--){
       if(h>need)continue;
       if(h===need-1&&need>2&&h<t-1)continue;
       if(h===need-1&&need>3&&h===t-1)continue;
       stars[j][h]=i;need-=h;
    }
    if(need)return false;
 }
 const eligible=(j,i)=>j!==i&&j!==mate[i];
 // Reserve clean unit bridges
 for(let [i,l] of slots){
   let found=false;
   for(let x=0;x<v;x++){
      let j=(x+(mode>>1))%v;
      if(stars[j][1]!==-1||!eligible(j,i))continue;
      if(stars[j].some(y=>y===i||y===l))continue;
      stars[j][1]=[i,l];found=true;break;
   }
   if(!found)return false;
 }
 const donates=(j,i)=>eligible(j,i)&&!(Array.isArray(stars[j][1])&&stars[j][1].includes(i));
 // Smaller groups getting only permitted weights, tightest first
 if(q){
    let i=v;
    for(let w=allowed[i];w>=1;w--)for(let j=0;j<v&&bins[i]>=w;j++)if(stars[j][w]===-1&&donates(j,i)){stars[j][w]=i;bins[i]-=w}
    if(bins[i])return false;
 }
 let start=v+(q?1:0);
 for(let w=t-1;w>=1;w--)for(let j=0;j<c;j++)if(stars[j][w]===-1){
    let i=-1;
    for(let l=start;l<c;l++)if(bins[l]>=w&&donates(j,l)&&(i<0||bins[i]<bins[l]))i=l;
    if(i>=0){stars[j][w]=i;bins[i]-=w}
 }
 if(bins.slice(start).some(Boolean))return false;
 return {stars,sizes,mate,D};
}
function verify(a,b,c,r,t,plan){
 const L=a+b-2,E=a*b-r,d=E-t*(L-t+1);
 function check(x){if(!x)throw Error("Bad certificate: "+[a,b,c,r,t])}
 check(r>=L+1 && t>=2 && a<=b && a>=2*t+1 && d>=0 && d<=t*(t-1));
 if(plan===true){check(r>=t*c && c>=2);return}
 const {stars,sizes}=plan;check(sizes.length===c && sizes.reduce((x,y)=>x+y,0)===r && stars.length===c);
 let ordinary=Array(c).fill(0),other=Array(c).fill(-1),donors=Array.from({length:c},()=>new Set()),width=Array(c).fill(1);
 let bridges=[];
 for(let j=0;j<c;j++){
  check(1<=sizes[j] && sizes[j]<=t && stars[j].length===sizes[j]);
  for(let w=1;w<sizes[j];w++){
   let i=stars[j][w];
   if(i===-1)continue;
   if(Array.isArray(i)){
    check(w===1 && i.length===2 && i[0]!==i[1]);
    let h=i[0],l=i[1];
    check(h>=0 && l>=0 && h<c && l<c && other[h]===-1&&other[l]===-1&&h!==j&&l!==j);
    other[h]=l;other[l]=h;bridges.push([j,h,l]);
   }else{
    check(Number.isInteger(i)&& i>=0 && i<c && i!==j);
    ordinary[i]+=2*w;donors[i].add(j);width[i]=Math.max(width[i],w+1);
   }
  }
 }
 for(const [j,h,l] of bridges)check(!donors[h].has(j)&&!donors[l].has(j)&&!donors[h].has(l)&&!donors[l].has(h));
 for(let i=0;i<c;i++){
  const s=sizes[i],A=a-s,B=b-s,e=ordinary[i],l=width[i],D=E-s*(L-s+1),paired=other[i]!==-1;
  check(paired? e===D-1 : e===D||e===D+1);
  if(s===t){check(donors[i].size<=1&&[...donors[i]].every(j=>sizes[j]===t));continue}
  for(let h=2;h<=A;h++){
   let gap=(A-h)*(B-h)-(paired&&h===2?1:0);
   check(gap>=0 && Math.floor(Math.max(0,2*l-h)**2/4)*e<=gap*l*(l-1));
  }
 }
}
function rescue(a,b,c,r){
 for(let [x,y,z] of [[a,b,c],[a,c,b],[b,c,a]]){
   let E=x*y-r,L=x+y-2;
   for(let t=2;t*2+1<=x;t++){
      let d=E-t*(L-t+1);if(d<0)break;if(d>t*(t-1))continue;
      for(let mode=0;mode<4;mode++){
       let plan=solve(x,y,z,r,t,mode);
       if(plan){ verify(x,y,z,r,t,plan);return true; }
      }
   }
 }
 return false;
}
function leftovers(){
 let fails=[];
 for(let [a,b,c,r] of boundedCandidates().ret)if(!rescue(a,b,c,r))fails.push([a,b,c,r]);
 return fails;
}
if(require.main===module){
 let data=leftovers();console.log(JSON.stringify(data));
}
module.exports={leftovers};
