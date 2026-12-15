'use strict';
const p=1009, cases=[[5,10,11],[5,12,14],[5,14,17],[6,6,7],[6,7,9],[6,8,11],[6,9,13],[7,7,11]];
const inv=Array(p).fill(0);inv[1]=1;for(let i=2;i<p;i++)inv[i]=p-Math.floor(p/i)*inv[p%i]%p;
function build(a,b,c,seed){let r=Math.ceil(a*b*c/(a+b+c-2)), m=a*b*c,d=a+b+c-2,n=r*d,state=seed>>>0;
const rv=()=>1+((state=(Math.imul(state,1664525)+1013904223)>>>0)%(p-1));let A=Array.from({length:m},()=>new Uint16Array(n));
for(let j=0;j<r;j++){let x=Array.from({length:a},rv),y=Array.from({length:b},rv),z=Array.from({length:c},rv),L=j*d;
for(let i=0;i<a;i++)for(let k=0;k<b;k++)for(let l=0;l<c;l++){
let v=A[(i*b+k)*c+l];v[L+i]=y[k]*z[l]%p;
if(k)v[L+a+k-1]=x[i]*z[l]%p;
if(l)v[L+a+b-2+l]=x[i]*y[k]%p;
}}
return {A,m,n,r};
}
function rk(A,m,n){let k=0;const piv=[];
for(let i=0;i<n&&k<m;i++){let j=k;while(j<m&&!A[j][i])j++;if(j===m)continue;
[A[j],A[k]]=[A[k],A[j]];let v=A[k],u=inv[v[i]];piv.push(i);
for(let q=k+1;q<m;q++){let w=A[q];if(!w[i])continue;let t=w[i]*u%p;w[i]=0;
for(let l=i+1;l<n;l++)w[l]=(w[l]+(p-t)*v[l])%p;
}k++}
return {rank:k,piv};
}
const ans=[];for(let k=0;k<cases.length;k++){const [a,b,c]=cases[k],seed=20261215+k;
const {A,m,n,r}=build(a,b,c,seed);
const {rank,piv}=rk(A,m,n);
if(rank!==m)throw Error(JSON.stringify({a,b,c,seed,rank,m}));
const row={a,b,c,r,seed,rows:m,columns:n,rank,lastPivot:piv[piv.length-1]};ans.push(row); }
console.log(JSON.stringify(ans));
