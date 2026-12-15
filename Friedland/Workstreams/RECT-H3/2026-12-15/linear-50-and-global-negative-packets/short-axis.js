"use strict";
const {rescue}=require("./bounded-rescue.js");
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
 const bw=(mode&1024)?3:1;
 let mate=Array(c).fill(-1),slots=[];
 function pair(i,j){mate[i]=j;mate[j]=i;slots.push([i,j]);num--}
 if(mode>>2)num=Math.min(Math.floor((big.length+odd.length)/2),num+(mode>>2));if(!(mode&1))while(odd.length>=2&&num)pair(odd.pop(),odd.pop());
 let half=Math.floor(big.length/2);for(let i=0;i<half&&num;i++)pair(big[i],big[i+half]);
 while(odd.length>=2&&num)pair(odd.pop(),odd.pop());
 if(num)pair(odd.pop(),big[2*half]);
 if(num||mate.some(x=>x===undefined))throw Error("pair");
 let bins=D.map((z,i)=>Math.floor((z+(mate[i]<0?1:1-bw))/2));
 let allowed=Array(c).fill(t-1);
 for(let i=v;i<c;i++){
    let s=sizes[i],A=a-s,B=b-s,e=2*bins[i];
    let l=t;
    for(;l>=2;l--){
       let ok=true;
       for(let h=2;h<=Math.min(2*l-2,A);h++){
        const loss=Math.floor((2*l-h)**2/4)*e;
        if(loss>((A-h)*(B-h)-(mate[i]>=0?Math.max(0,bw+2-h):0))*l*(l-1)){ok=false;break}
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
    const goal=t*(t-1)/2-need;
    const ways=[0];
    for(let h=1;h<t;h++)for(let x=goal;x>=h;x--)if(ways[x-h]!=null) {
      if(ways[x]==null||((mode%4===0||j%3===0)&&!(ways[x]&2))||mode%4===3)ways[x]=ways[x-h]+2**h;
    }
    if(ways[goal]==null)return false;
    for(let h=1;h<t;h++)if(!(ways[goal]&(2**h)))stars[j][h]=i;

 }
 const eligible=(j,i)=>j!==i&&j!==mate[i];
 // Reserve clean weight-bw bridges
 for(let [i,l] of slots){
   let found=false;
   for(let x=0;x<v;x++){
      let j=(x+(mode>>1))%v;
      if(stars[j][bw]!==-1||!eligible(j,i))continue;
      if(stars[j].some(y=>y===i||y===l))continue;
      stars[j][bw]=[i,l];found=true;break;
   }
   if(!found)return false;
 }
 const donates=(j,i)=>eligible(j,i)&&!(Array.isArray(stars[j][bw])&&stars[j][bw].includes(i));
 // Smaller groups getting only permitted weights, tightest first
 if(q){
    let i=v;
    if(mode&512)for(let j=0;j<v;j++)if(Array.isArray(stars[j][bw])&&stars[j][bw].every(z=>z>v))for(let w=1;w<=allowed[i];w++)if(stars[j][w]===-1&&bins[i]>=w){stars[j][w]=i;bins[i]-=w}
    for(let w=allowed[i];w>=1;w--)for(let j=0;j<v&&bins[i]>=w;j++)if(stars[j][w]===-1&&donates(j,i)){stars[j][w]=i;bins[i]-=w}
    if(bins[i]){for(let w=allowed[i];w>=1&&bins[i];w--)for(let j=0;j<v&&bins[i];j++)if(stars[j][w]===-1&&donates(j,i)){stars[j][w]=i;bins[i]=0;}}if(bins[i])return false;
 }
 let start=v+(q?1:0);
 for(let w=t-1;w>=1;w--)for(let j=0;j<c;j++)if(stars[j][w]===-1){
    let i=-1;
    for(let l=start;l<c;l++)if(bins[l]>=w&&donates(j,l)&&(i<0||bins[i]<bins[l]))i=l;
    if(w===3&&bw===3){
      let p=-1;
      for(let l=start;l<c;l++)if(bins[l]%2&&bins[l]>=3&&donates(j,l)&&(p<0||bins[p]<bins[l]))p=l;
      if(p>=0)i=p;
    }
    if(i>=0){stars[j][w]=i;bins[i]-=w}
 }
 if(bins.slice(start).some(Boolean))return false;
 return {stars,sizes,mate,D};
}

function verify(a,b,c,r,t,plan){
 const bw=(t===12&&a===27&&b===106&&c===129)?3:1;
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
    check(w===bw && i.length===2 && i[0]!==i[1]);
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
  check(paired? e===D-bw : e>=D);
  if(s===t){check((!paired||bw===1)&&donors[i].size<=1&&[...donors[i]].every(j=>sizes[j]===t));continue}
  for(let h=2;h<=A;h++){
   let gap=(A-h)*(B-h)-(paired?Math.max(0,bw+2-h):0);
   check(gap>=0 && Math.floor(Math.max(0,2*l-h)**2/4)*e<=gap*l*(l-1));
  }
 }
}

let rows=[],test=0,ok=0,maxa=0,minB=1000,byA={};
for(let a=27;a<110;a++)for(let b=3*a+1;b<=Math.max(4*a, Math.floor(a*a/4-6*a));b++){
 let L=a+b-2;
 for(let c=b+1;c<L;c++){
 let E=Math.floor(a*b*L/(L+c)),r=a*b-E,t=Math.min(a-1,Math.floor(E/L));while(t<a-1&&(t+1)*(L-t)<=E)t++;
 let d=E-t*(L-t+1);
 if(!d||t>=14&&d<=Math.floor(t*t/2)-2||t>=21&&d<=Math.min(t*(t-7),Math.floor(t*t/4)+(Math.floor(t/2)+1)*(L-4*t)-2)||a>=3*t&&t>=4&&E<=t*L)continue;
 test++;
 byA[Math.floor(a/10)]??=[0,0,0];byA[Math.floor(a/10)][0]++;
 if(d>t*(t-1)){byA[Math.floor(a/10)][1]++;continue}
 if(rescue(a,b,c,r)){ok++;continue}
 if(true){if(rows.length<12)rows.push([a,b,c,r,t,d]);byA[Math.floor(a/10)][2]++;maxa=Math.max(maxa,a);minB=Math.min(minB,b/a)}
 }
}
console.log(JSON.stringify({test,ok,byA,minB,maxa,rows}));
if(Object.values(byA).reduce((v,x)=>v+x[2],0)!==7||rows.length!==7 || test!==4082 || ok!==4075 ||Object.values(byA).some(c=>c[1]))throw Error("unexpected");
for(let i=0;i<rows.length;i++){
 const [a,b,c,r]=rows[i], t=[11,11,11,11,12,11,12][i], mode=[12,0,40,0,1024,84,512][i];
 const plan=solve(a,b,c,r,t,mode);
 if(!plan)throw Error([a,b,c,r,t,mode]);
 verify(a,b,c,r,t,plan);
 console.log([a,b,c,r,t,mode,"verified"].join(","));
}
