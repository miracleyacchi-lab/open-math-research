// Independent fresh-axis exact finite-field rank check. Not a general proof.
"use strict";
const p=1009,ok=b=>{if(!b)throw Error("invariant");};
const norm=x=>((x%p)+p)%p;
const inv=new Int32Array(p).fill(1);
for(let x=2;x<p;x++)inv[x]=norm(p-Math.floor(p/x)*inv[p%x]);
class Matrix{
 constructor(n){this.n=n;this.rows=Array(n).fill(null);this.rank=0;}
 add(v){
   for(let j=0;j<this.n;j++)if(v[j]){
     if(!this.rows[j]){
       const u=inv[v[j]];for(let k=j;k<this.n;k++)v[k]=v[k]*u%p;
       this.rows[j]=v;this.rank++;return;
     }
     let u=v[j],w=this.rows[j];
     for(let k=j;k<this.n;k++)v[k]=norm(v[k]-u*w[k]);
   }
 }
 kernel(){
   const out=[];
   for(let j=0;j<this.n;j++)if(!this.rows[j]){
     let u=new Int32Array(this.n);u[j]=1;
     for(let k=j-1;k>=0;k--)if(this.rows[k]){
       let t=0;for(let i=k+1;i<=j;i++)t=(t+this.rows[k][i]*u[i])%p;
       u[k]=norm(-t);
     }
     out.push(u);
   }
   return out;
 }
}

function proj(w,M){
 const v=w.slice(),z=new Int32Array(M.n-M.rank);
 for(let j=0,k=0;j<M.n;j++){
   const u=v[j],row=M.rows[j];
   if(!row)z[k++]=u;else if(u)for(let l=j;l<M.n;l++)v[l]=norm(v[l]-u*row[l]);
 }
 return z;
}
let state=0x807aa5ef;function rng(){state=(Math.imul(1664525,state)+1013904223)>>>0;return state%p;}
function run(a,b,c){
 const L=a+b-2,r=Math.ceil(a*b*c/(L+c)),E=a*b-r,s=Math.floor(E/L),Y=E-s*L,v=r-s*c,g=a-s,h=c*g;
 ok(a<=b&&b<c&&c<(a-1)*(b-1)&&s>=1&&v*L===c*Y&&0<Y&&Y<L&&E<(s+1)*(L-s)&&L%Y!==0);
 const x=Array.from({length:r},()=>Int32Array.from({length:a},rng));
 const owner=[];
 for(let i=0;i<c;i++){
   const m=new Matrix(a);for(let j=i*s;j<(i+1)*s;j++)m.add(x[j].slice());
   ok(m.rank===s);owner.push(m);
 }
 const xb=x.map(w=>owner.map(m=>proj(w,m)));
 const N=Array.from({length:v},(_,j)=>Array.from({length:c},(_,i)=>i).filter(i=>Math.max(i*Y,j*L)<Math.min((i+1)*Y,(j+1)*L)));
 const Q=new Matrix(h);
 for(let j=0;j<v;j++){
   let w=new Int32Array(h);for(let i of N[j])w.set(xb[s*c+j][i],i*g);Q.add(w);
 }
 ok(Q.rank===v&&N.every(l=>l.length>=2));
 const d=h-v,uSize=c+a-2,spaces=[];
 for(let l=0;l<r;l++){
   const S=new Matrix(d);
   function addAt(i,w0){let w=new Int32Array(h);w.set(w0,i*g);S.add(proj(w,Q));}
   for(let i=0;i<c;i++)addAt(i,xb[l][i]);
   if(l<s*c){
      let i=Math.floor(l/s),j=(i+1)%c;
      for(let k=0;k<g;k++){let e=new Int32Array(g);e[k]=1;addAt(i,e);}
      for(let k=i*s;k<(i+1)*s;k++)addAt(j,xb[k][j]);
   }else{
      for(let k=0;k<a;k++){
          let w=new Int32Array(h),e=new Int32Array(a);e[k]=1;
          for(let i of N[l-s*c])w.set(proj(e,owner[i]),i*g);
          S.add(proj(w,Q));
      }
   }
   if(S.rank!==uSize)return [-1,l,S.rank,uSize];
   spaces.push(S);
 }
 const width=d-uSize,residual=b*width;ok(residual===(r-b)*uSize);
 const D=new Matrix(residual);
 for(let l=b;l<r;l++){
    const y=Array.from({length:b},rng);
    for(let v0 of spaces[l].rows)if(v0){
       const w=new Int32Array(residual);
       for(let k=0;k<b;k++){
           const z=proj(v0,spaces[k]);
           for(let j=0;j<width;j++)w[k*width+j]=z[j]*y[k]%p;
       }
       D.add(w);
    }
 }
 return [residual,D.rank];
}
const cases=[[4,5,7],[4,7,9],[4,8,10],[5,6,9],[4,9,11],[7,8,13],[6,13,17]];
const records=[];
let coordinateCuts=0;
for(const dims of cases){
   let res=run(...dims);
   if(res[0]!==res[1])res=run(...dims);
   records.push({dims,size:res[0],rank:res[1]});
   ok(res[0]===res[1]&&res[0]>0);
   const [a,b,c]=dims,L=a+b-2,r=Math.ceil(a*b*c/(L+c)),E=a*b-r,s=Math.floor(E/L),Y=E-s*L,v=r-s*c;
   const masks=Array.from({length:v},(_,j)=>Array.from({length:c},(_,i)=>i).reduce((w,i)=>w|((Math.max(i*Y,j*L)<Math.min((i+1)*Y,(j+1)*L)?1:0)<<i),0));
   for(let mask=0;mask<(1<<c);mask++){
     let k=0,vK=0,A=0,twice=0,single=0;
     for(let i=0;i<c;i++)k+=(mask>>i)&1;
     for(let m0 of masks){
       let m=m0&mask;
       if(m===0)continue;
       vK++;
       if((m&(m-1))===0){A++;if(single&m)twice++;single|=m;}
     }
     ok(L*vK-k*Y>=(L-Y)*A);
     ok(L*vK-k*Y-(2*s+1)*A-(a===2*s+1?s*(A-twice):0)>=0);
     coordinateCuts++;
   }
}
// For the abstract example only: one concrete rank-nine matrix (skew proof supplies upper bound).
const counter=new Matrix(10),z0=[0,1,4,7,11];
for(let i=0;i<5;i++)for(let k=0;k<2;k++){
  const w=new Int32Array(10),supp=k===0?[i]:[(i+4)%5,(i+1)%5];
  for(let j of supp){w[j]=1;w[5+j]=z0[i];}
  counter.add(w);
}
ok(counter.rank===9);
console.log(JSON.stringify({verified:records.length,records,coordinateCuts,abstractDensityCounterexample:{size:10,rank:counter.rank}}));
