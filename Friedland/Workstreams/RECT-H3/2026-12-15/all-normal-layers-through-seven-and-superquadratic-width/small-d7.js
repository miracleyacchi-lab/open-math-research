"use strict";
const P=1009;
const log=(o)=>console.log(JSON.stringify(o));
const assert=(v,m)=>{if(!v)throw Error(m)};
const inv=new Int32Array(P); inv[1]=1;
for(let i=2;i<P;i++)inv[i]=P-((Math.floor(P/i)*inv[P%i])%P);
function rref(rows,n,up=true){
 const M=rows.map(x=>Int32Array.from(x)), piv=[];
 for(let j=0;j<n;j++){
   let k=piv.length,i=k;
   while(i<M.length&&!M[i][j])i++;
   if(i===M.length)continue;
   [M[k],M[i]]=[M[i],M[k]];
   let u=inv[M[k][j]];
   for(let l=j;l<n;l++)M[k][l]=(M[k][l]*u)%P;
   for(let h=up?0:k+1;h<M.length;h++)if(h!==k&&M[h][j]){
     let z=M[h][j];M[h][j]=0;
     for(let l=j+1;l<n;l++)M[h][l]=(M[h][l]+P*P-z*M[k][l])%P;
   }
   piv.push(j);if(piv.length===M.length)break;
 }
 return [M,piv];
}
function nulls(A,n){
 const [M,piv]=rref(A,n), S=new Set(piv), rows=[];
 for(let j=0;j<n;j++)if(!S.has(j)){
   const row=new Int32Array(n);row[j]=1;
   for(let i=0;i<piv.length;i++)row[piv[i]]=(P-M[i][j])%P;
   rows.push(row);
 }
 return rows;
}
const gcd=(a,b)=>b?gcd(b,a%b):a;
const binom=(n,k)=>{let z=1;for(let i=1;i<=k;i++)z=z*(n-i+1)/i;return Math.round(z)};
function covered(a,b,d,r,E){
 if(d>b-2)return false;
 const m=Math.floor(E/d),s=E%d;
 if(s===0)return true;
 if(s===1&&(m+d<=b||m+1+m*Math.ceil((d-1)/m)<=b))return true;
 const g=gcd(d,s),v=d/g,q=s/g;
 if(a>=s+4&&m-1+v+q<=b&&r-q>=v*m+binom(v*s,s)-1)return true;
 const u=Math.min(a-3,b-d-1);
 const sh=(d-s)%s;
 return s>=2&&u>=2&&m*u>=s&&1+m*Math.ceil(d/s)<=b&&(!sh||m>=s+sh-1);
}
function witness(a,b,c,d,r,E,seed){
 let st=seed>>>0,N=a*b;
 const cap=Math.min(8,Math.ceil((b+c)/2));
 function next(){ st^=st<<13;st^=st>>>17;st^=st<<5;return (st>>>0)%cap; }
 const rect=(x,y)=>Array.from({length:x},()=>Array.from({length:y},next));
 const x=rect(r,a),y=rect(r,b),z=rect(r,c);
 if([...x,...y,...z].some(u=>!u.some(Boolean)))return false;
 const prod=(x,y)=>x.flatMap(u=>y.map(v=>u*v));
 const W=nulls(x.map((u,i)=>prod(u,y[i])),N);
 if(W.length!==E)return false;
 const G=nulls(Array.from({length:c},(_,i)=>z.map(v=>v[i])),r);
 if(G.length!==r-c)return false;
 const cols=[];
 for(let i=0;i<r;i++){
   const norm=[];
   for(let u=0;u<a;u++)norm.push(W.map(F=>{
     let s=0;for(let v=0;v<b;v++)s+=F[u*b+v]*y[i][v];return s%P;
   }));
   for(let v=0;v<b;v++)norm.push(W.map(F=>{
     let s=0;for(let u=0;u<a;u++)s+=F[u*b+v]*x[i][u];return s%P;
   }));
   const K=nulls(norm,E); if(K.length!==d)return false;
   for(let f of K)cols.push(G.flatMap(g=>Array.from(f,v=>v*g[i]%P)));
 }
 const rank=rref(cols,(r-c)*E,false)[1].length;
 return rank===d*r;
}
const counts={};
for(const d of [7]){
 let count=0,total=0;
 for(let a=5;a<30;a++)for(let b=a;b<Math.max(4*a,d*d);b++){
   const N=a*b,L=a+b-2,E=L+d,r=N-E;
   if(covered(a,b,d,r,E))continue;
   const lo=Math.floor(N*L/(E+1))-L+1, hi=Math.floor(N*L/E)-L;
   const cMax=Math.min((a-1)*(b-1)-1,hi);
   for(let c=cMax;c>=Math.max(b+1,lo)&&c===cMax;c++){
     assert(Math.ceil(N*c/(L+c))===r,"critical r mismatch");
     let k=0,base=d*1000000+a*10000+b*100+c;
     for(;k<200;k++)if(witness(a,b,c,d,r,E,base+k))break;
     assert(k<200,"no witness for "+[a,b,c,d]);
     log({d,a,b,c,cMin:Math.max(b+1,lo),r,seed:base+k,prime:P,gale_rank:d*r,tangent_rank:N*c});
     count++;total+=N*c;
   }
 }
 counts[d]=[count,total];
}
log({summary:counts});
