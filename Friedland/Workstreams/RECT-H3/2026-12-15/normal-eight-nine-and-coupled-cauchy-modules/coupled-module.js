"use strict";
const p=1009,m=x=>((x%p)+p)%p;
const pow=(x,k)=>{let a=1;for(x=m(x);k;k>>=1,x=m(x*x))if(k&1)a=m(a*x);return a;};
const {wi,wj,G,T}={"wi":[387,292,288,440,473,864,183,235,467,616,295],"wj":[26,531,765,340,7,67,399,890,121],"G":[[561,515],[688,201],[354,785],[474,110],[377,583],[954,843],[699,163],[893,145],[471,857],[50,138],[109,825]],"T":[565,14,913,606,599,205,275,60,1008],"piv":[561,561,733,799,274,520,959,182,833,787,218,514,615,207,911,295,943,701,380,883,763,646]};
const cols=Array.from({length:11},(_,i)=>Array.from({length:2},(_,q)=>G[i].flatMap(g=>[g*+(q===0),g*+(q===1),...wj.map((w,j)=>m(g*(q ? 1-T[j]:T[j])*(w-wi[i])*pow((i+1)-(j+21),p-2)))]))).flat();
let rank=0,det=1;
for(let j=0;j<22;j++){
 let i=j;while(i<22&&cols[i][j]===0)i++;
 if(i===22)throw Error("singular module");
 [cols[j],cols[i]]=[cols[i],cols[j]];if(i!==j)det=m(-det);
 const u=cols[j][j];det=m(det*u);rank++;
 for(let r=j+1;r<22;r++){
  const z=m(cols[r][j]*pow(u,p-2));
  for(let k=j;k<22;k++)cols[r][k]=m(cols[r][k]-z*cols[j][k]);
 }
}
if(rank!==22||det===0)throw Error("rank");
console.log(JSON.stringify({prime:p,rank,determinant:det,scope:"one local Cauchy module only"}));
