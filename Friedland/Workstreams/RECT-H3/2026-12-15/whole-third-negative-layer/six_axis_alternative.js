
const expected=[[6,8,9],[6,9,11],[6,10,13]], residual=[];
for(let b=6;b<=88;b++){
 const a=6,L=b+4,E=2*L+3,r=a*b-E;
 const c0=Math.max(b+1,1+Math.floor((r-1)*L/(E+1))), c1=Math.min(5*(b-1)-1,Math.floor(r*L/E));
 for(let c=c0;c<=c1;c++){
  const J=r-2*c,P=c-J,k=Math.ceil(P/J),sig=J*L-3*c,v=L%3,h=(L-3-v)/3,f=4*(h+1)+3;
  if(b>=10&&P>=2*J&&c<=J*Math.floor(L/3)&&3*(b-3)>=2*k+3&&4*(b-5)>=2*k)continue;
  const explicit=b===42&&c===76&&J===5&&v===1&&P-5*h===1;
  if(v&&sig<J*v&&b>=9&&L>=20&&h>=5&&3*(b-3)>=f+2&&(explicit||P>=(v===1?6*h+8:4*h+10)))continue;
  residual.push([a,b,c]);
 }
}
if(JSON.stringify(residual)!==JSON.stringify(expected))throw Error(JSON.stringify(residual));
'use strict';
const p=1009, cases=residual;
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
const {A,m,n,r}=build(a,b,c,seed); if(a*b-r!==2*(a+b-2)+3)throw Error('not third negative');
const {rank,piv}=rk(A,m,n);
if(rank!==m)throw Error(JSON.stringify({a,b,c,seed,rank,m}));
const row={a,b,c,r,seed,rows:m,columns:n,rank,lastPivot:piv[piv.length-1]};ans.push(row); }
console.log(JSON.stringify(ans));
