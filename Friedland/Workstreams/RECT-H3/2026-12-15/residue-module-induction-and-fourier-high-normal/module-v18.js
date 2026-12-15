"use strict";
const P=1009,mod=x=>((x%P)+P)%P,inv=[0,1];
for(let i=2;i<P;i++)inv[i]=P-Math.floor(P/i)*inv[P%i]%P;
const gcd=(a,b)=>b?gcd(b,a%b):a;
function rng(seed){let s=seed|0;return()=>{s^=s<<13;s^=s>>>17;s^=s<<5;return(s>>>0)%P;};}
function rank(A,cols){
 let r=0;for(let j=0;j<cols;j++){
  let i=r;while(i<A.length&&A[i][j]===0)i++;if(i===A.length)continue;
  [A[i],A[r]]=[A[r],A[i]];
  let u=inv[A[r][j]];
  for(let h=r+1;h<A.length;h++){const z=A[h][j]*u%P;if(!z)continue;
   for(let k=j;k<cols;k++)A[h][k]=(A[h][k]+P*P-z*A[r][k])%P;
  }r++;
  if(r===A.length)break;
 }return r;
}
function test(v,q,ell,seed){
 const Z=2*v+q,M=Z-v,z=2*ell+Math.floor(ell*q/v);
 const R=rng(seed);
 const wi=Array.from({length:z},R), wj=Array.from({length:M},R);
 const G=Array.from({length:z},()=>Array.from({length:ell},R));
 const T=Array.from({length:M},()=>{const t=Array.from({length:v-1},R);t.push(mod(1-t.reduce((a,b)=>a+b,0)));return t;});
 const K=Array.from({length:z},(_,i)=>Array.from({length:M},(_,j)=>mod((wj[j]-wi[i])*inv[mod(i-z-j)])));
 const MA=Array.from({length:z*v},(_,u)=>{
  const i=Math.floor(u/v),s=u%v;
  return Int32Array.from(G[i].flatMap(g=>[
   ...Array.from({length:v},(_,j)=>+(j===s)*g),
   ...Array.from({length:M},(_,j)=>mod(g*T[j][s]*K[i][j]))
 ]));});
 return [rank(MA,Z*ell),z*v,Z*ell];
}
let tests=0;
for(let v=2;v<=18;v++)for(let q=1;q<v;q++)if(gcd(q,v)===1)for(let ell=1;ell<=v;ell++){
 const seed=217983+10000*v+200*q+ell;
 let solved=false,best=0,need=0;
 for(let retry=0;retry<6;retry++){
   let [x,n,m]=test(v,q,ell,seed+retry*92371);
   best=Math.max(best,x);need=n;
   if(x===n){console.log(JSON.stringify({v,q,ell,seed:seed+retry*92371,rank:x,cols:m}));solved=true;break;}
 }
 if(!solved)throw Error(JSON.stringify({v,q,ell,best,need}));
 tests++;
}
console.log(JSON.stringify({tests,prime:P}));

