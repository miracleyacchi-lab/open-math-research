import {readFileSync} from 'node:fs';
import {join} from 'node:path';
function replay(src){
 const need=(b,s)=>{if(!b)throw Error(s)};
 const arr=k=>{const m=src.match(new RegExp("\\b"+k+"\\s*(?::[^\\n]*?)?\\s*:=\\s*#\\[([^\\]]*)\\]"));need(m,"missing "+k);return m[1].trim()?m[1].split(",").map(x=>BigInt(x.trim())):[]};
 const small=k=>arr(k).map(v=>{const n=Number(v);need(Number.isSafeInteger(n),"unsafe "+k);return n});
 const [h,t,j,e,f,p]=src.match(/Data (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) :=/).slice(1).map(Number);
 const [br,fr]=src.match(/StagesOK sel (\d+) (\d+) :=/).slice(1).map(Number);
 const b=h+2*j,c=b+e,r=t+3*j,n=3*b*c,w=3+b+c,own=r*w,orig=own+f+3*p;
 const [x,y,z,dy,dz,py,pz,cols,swaps]=["x","y","z","dy","dz","py","pz","cols","swaps"].map(small),dep=arr("dep");
 need(x.length===3*r&&y.length===r*b&&z.length===r*c&&dy.length===r*b&&dz.length===r*c&&py.length===p*b&&pz.length===p*c&&dep.length===63*j,"shapes");
 need(cols.length===n&&swaps.length===n&&new Set(cols).size===n,"selected columns");
 let supports=0,stages=0,dependencies=0;
 for(let s=0;s<r;s++)for(const [len,F,D] of [[b,y,dy],[c,z,dz]])for(let k=0;k<len;k++){
  const ok=s<t?(h===6?k<h:k===s):h<=k&&Math.floor((k-h)/2)===Math.floor((s-t)/3);
  need(ok||F[s*len+k]===0,"support");need(!(s<t||h<=k)||D[s*len+k]===0,"perturbation");need(h===6||s>=t||k!==s||F[s*len+k]===1,"unit mark");supports++;
 }
 for(let k=0;k<n;k++){const u=cols[k];need(u>=0&&u<orig+3*j,"col bound");const got=u<own?0:u>=orig?1+Math.floor((u-orig)/3):u<own+f?j+1:j+2+Math.floor((u-own-f)/3);const exp=k<br?0:k<br+3*j?1+Math.floor((k-br)/3):k<br+3*j+fr?j+1:j+2+Math.floor((k-br-3*j-fr)/3);need(got===exp,"stage");stages++}
 const lc=(u,l)=>{const k=l%7,s=t+3*Math.floor(u/3)+Math.floor(l/7);return s*w+(k<3?k:k<5?3+h+2*Math.floor(u/3)+k-3:3+b+h+2*Math.floor(u/3)+k-5)};
 const locals=Array.from({length:3*j},(_,u)=>Array.from({length:21},(_,l)=>lc(u,l)));
 function entry(row,col,derivative=false){
  const i=Math.floor(row/(b*c)),k=Math.floor(row/c)%b,l=row%c;
  if(col<own){const s=Math.floor(col/w),a=col%w,X=x[s*3+i],Y=y[s*b+k],Z=z[s*c+l],Y1=dy[s*b+k],Z1=dz[s*c+l];return a<3?(a===i?(derivative?Y1*Z+Y*Z1:Y*Z):0):a<3+b?(a-3===k?X*(derivative?Z1:Z):0):(a-3-b===l?X*(derivative?Y1:Y):0)}
  if(derivative)return 0;
  if(col<own+f)return k<h&&l<h&&col-own===i*h*h+k*h+l?1:0;
  const s=Math.floor((col-own-f)/3),a=(col-own-f)%3;return a===i?py[s*b+k]*pz[s*c+l]:0;
 }
 function short(row,u,deriv){let v=0n;for(let l=0;l<21;l++)v+=BigInt(entry(row,locals[u][l],deriv))*dep[u*21+l];return v}
 const mod=x=>((x%101)+101)%101;
 const A=Array.from({length:n},(_,row)=>Uint16Array.from(cols,col=>col<orig?mod(entry(row,col)):Number((short(row,col-orig,true)%101n+101n)%101n)));
 for(let i=0;i<n;i++)for(let u=0;u<3*j;u++){need(short(i,u,false)===0n,"integer dependency "+i+","+u);dependencies++}
 let changedRows=0,updates=0;
 for(let k=0;k<n;k++){
  const p=swaps[k];need(p>=k&&p<n,"pivot index");[A[k],A[p]]=[A[p],A[k]];
  const pivot=A[k][k];need(pivot!==0,"zero pivot "+k);
  for(let i=k+1;i<n;i++){const c=A[i][k];if(c===0)continue;changedRows++;for(let l=k;l<n;l++){A[i][l]=mod(pivot*A[i][l]-c*A[k][l]);updates++}}
 }
 let zeroChecks=0;for(let i=0;i<n;i++){need(A[i][i]!==0,"zero diagonal");for(let j=0;j<i;j++){need(A[i][j]===0,"lower triangle");zeroChecks++}}
 return {h,t,j,e,f,p,br,fr,n,supports,stages,dependencies,pivots:n,changedRows,updates,zeroChecks};
}
const root=process.argv[2]||'.';const records=[];
for(const p of ["Friedland/Research/2026-12-08/uniform-satellite-overmark/LeanTemplates/Templates0.lean","Friedland/Research/2026-12-08/uniform-satellite-overmark/LeanTemplates/Templates1.lean","Friedland/Research/2026-12-08/uniform-satellite-overmark/LeanTemplates/Templates2.lean","Friedland/Research/2026-12-08/uniform-satellite-overmark/LeanTemplates/Templates3.lean"])for(const m of readFileSync(join(root,p),'utf8').matchAll(/namespace Tile(\d+)\n([\s\S]*?)\nend Tile\d+/g)){
 if(![8,36,15,16,17,37,23,24,25,26,38,30,31,32,33,34,35,39].includes(+m[1]))continue;records.push({id:+m[1],...replay(m[2])});
}
if(records.length!==18)throw Error('coverage');console.log(JSON.stringify(records,null,2));
