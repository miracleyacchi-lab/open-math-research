import {readFileSync} from 'node:fs';
function makeCertificate(src){
 const need=(x,msg)=>{if(!x)throw Error(msg)};
 const mod=x=>Number((x%101n+101n)%101n);
 const m=x=>((x%101)+101)%101;
 const arr=key=>{let a=src.match(new RegExp("\\b"+key+"\\s*(?::[^\\n]*?)?\\s*:=\\s*#\\[([^\\]]*)\\]"));need(a,"missing "+key);return a[1].trim()?a[1].split(",").map(s=>BigInt(s.trim())):[]};
 const [h,t,j,e,f,p]=src.match(/Data (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) :=/).slice(1).map(Number);
 const b=h+2*j,c=b+e,r=t+3*j,n=3*b*c,w=3+b+c,own=r*w,orig=own+f+3*p;
 const [x,y,z,dy,dz,py,pz,dep,cols0,swaps0]=["x","y","z","dy","dz","py","pz","dep","cols","swaps"].map(arr);
 const cols=cols0.map(Number),swaps=swaps0.map(Number);
 need(cols.length===n&&swaps.length===n&&new Set(cols).size===n,"shape");
 const local=(u,l)=>{let k=l%7,s=t+3*Math.floor(u/3)+Math.floor(l/7);return s*w+(k<3?k:k<5?3+h+2*Math.floor(u/3)+k-3:3+b+h+2*Math.floor(u/3)+k-5)};
 const entry=(row,col,deriv=false)=>{
   let i=Math.floor(row/(b*c)),k=Math.floor(row/c)%b,l=row%c;
   if(col<own){let s=Math.floor(col/w),a=col%w,X=x[s*3+i],Y=y[s*b+k],Z=z[s*c+l],Y1=dy[s*b+k],Z1=dz[s*c+l];return a<3?(a===i?(deriv?Y1*Z+Y*Z1:Y*Z):0n):a<3+b?(a-3===k?X*(deriv?Z1:Z):0n):(a-3-b===l?X*(deriv?Y1:Y):0n);}
   if(deriv)return 0n;
   if(col<own+f)return k<h&&l<h&&col-own===i*h*h+k*h+l?1n:0n;
   let s=Math.floor((col-own-f)/3),a=(col-own-f)%3;return a===i?py[s*b+k]*pz[s*c+l]:0n;
 };
 const short=(row,u,deriv)=>{let sum=0n;for(let l=0;l<21;l++)sum+=entry(row,local(u,l),deriv)*dep[u*21+l];return sum;};
 const A=Array.from({length:n},(_,row)=>cols.map(col=>mod(col<orig?entry(row,col):short(row,col-orig,true))));
 let deps=0;for(let row=0;row<n;row++)for(let u=0;u<3*j;u++){need(short(row,u,false)===0n,"dependency");deps++}
 let U=A.map(a=>a.slice()),L=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j))),perm=Array.from({length:n},(_,i)=>i);
 function inv(x){need(x!==0,"zero pivot");for(let i=1;i<101;i++)if(x*i%101===1)return i;throw Error("inverse");}
 for(let k=0;k<n;k++){
   let s=swaps[k];need(s>=k&&s<n,"pivot index");
   [U[k],U[s]]=[U[s],U[k]];[perm[k],perm[s]]=[perm[s],perm[k]];
   for(let j=0;j<k;j++)[L[k][j],L[s][j]]=[L[s][j],L[k][j]];
   let a=inv(U[k][k]);
   for(let i=k+1;i<n;i++){let f=m(U[i][k]*a);L[i][k]=f;if(f)for(let l=k;l<n;l++)U[i][l]=m(U[i][l]-f*U[k][l]);}
 }
 let checks=0;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){need(L[i][i]===1&&U[i][i]!==0,"diag");need(i>=j||L[i][j]===0,"L");need(i<=j||U[i][j]===0,"U");let dot=m(L[i].reduce((s,x,k)=>s+x*U[k][j],0));need(dot===A[perm[i]][j],"PLU");checks++}
 need(new Set(perm).size===n,"permutation");
 const packRow=row=>row.reduceRight((v,d)=>101n*v+BigInt(d),0n).toString();
 const lower=L.map(packRow),upper=U.map(packRow);
 let packedChecks=0;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){need(Number(BigInt(lower[i])/101n**BigInt(j)%101n)===L[i][j],"pack L");need(Number(BigInt(upper[i])/101n**BigInt(j)%101n)===U[i][j],"pack U");packedChecks+=2;}
 return {n,perm,lower,upper,checks,deps,packedChecks,diag:U.map((r,i)=>r[i])};
}
console.log(JSON.stringify(makeCertificate(readFileSync(process.argv[2],'utf8')),null,2));
