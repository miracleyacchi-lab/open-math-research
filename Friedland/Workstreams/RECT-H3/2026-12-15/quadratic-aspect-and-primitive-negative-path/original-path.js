// Small exact finite-field witnesses for the proposed nonclustered path.
// Uses genuine transported cross columns and genuine prescribed exception arms,
// on the quotient dual of radial and owner constraints. Not a universal proof.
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
const cases=[[7,8,13],[5,16,19],[11,12,42],[6,13,17],[5,20,23],[9,16,46],[8,21,54],[6,15,19],[9,18,25],[5,24,27],[7,36,82],[7,16,28],[15,16,87],[10,15,46],[9,18,50],[5,26,29],[6,30,51],[8,25,31]];
let state=0x4ac7fcc8;
function rnd(){state=(Math.imul(1664525,state)+1013904223)>>>0;return state%p;}
function run(a,b,c){
 const L=a+b-2,r=Math.ceil(a*b*c/(L+c)),E=a*b-r,s=Math.floor(E/L),Y=E-s*L,v=r-s*c,n=a*b;
 ok(a>=4&&a<=b&&b<c&&c<(a-1)*(b-1)&&v*L===c*Y&&Y>=2&&Y<L&&L%Y!==0);
 const x=Array.from({length:r},()=>Array.from({length:a},rnd));
 const y=Array.from({length:r},()=>Array.from({length:b},rnd));
 const ij=(i,j)=>i*b+j;
 function product(h,k){const z=new Int32Array(n);for(let i=0;i<a;i++)for(let j=0;j<b;j++)z[ij(i,j)]=x[h][i]*y[k][j]%p;return z;}
 const radial=new Matrix(n);for(let h=0;h<r;h++)radial.add(product(h,h));
 ok(radial.rank===r);
 const bases=[];
 for(let u=0;u<c;u++){
   const mat=new Matrix(n);mat.rows=radial.rows.slice();mat.rank=radial.rank;
   for(let h=u*s;h<(u+1)*s;h++){
     for(let i=0;i<a;i++){let z=new Int32Array(n);for(let j=0;j<b;j++)z[ij(i,j)]=y[h][j];mat.add(z);}
     for(let j=0;j<b;j++){let z=new Int32Array(n);for(let i=0;i<a;i++)z[ij(i,j)]=x[h][i];mat.add(z);}
   }
   let w=((u+c-1)%c)*s;
   for(let k=w;k<w+s;k++)for(let h=w;h<w+s;h++)if(h!==k)mat.add(product(h,k));
   if(mat.rank!==n-Y)return [-1,mat.rank];
   bases.push(mat.kernel());
 }
 const whole=new Matrix(c*Y);
 for(let j0=0;j0<v;j0++){
   const e=s*c+j0,alpha=Array.from({length:c},(_,u)=>Math.max(u*Y,j0*L)<Math.min((u+1)*Y,(j0+1)*L)?1+(rnd()%(p-1)):0);
   for(let i=0;i<a;i++){
      let z=new Int32Array(c*Y);
      for(let h=0;h<c;h++)if(alpha[h])for(let k=0;k<Y;k++){
        let sum=0,F=bases[h][k];for(let j=0;j<b;j++)sum=(sum+F[ij(i,j)]*y[e][j])%p;
        z[h*Y+k]=sum*alpha[h]%p;
      }
      whole.add(z);
   }
   for(let j=0;j<b;j++){
      let z=new Int32Array(c*Y);
      for(let h=0;h<c;h++)if(alpha[h])for(let k=0;k<Y;k++){
        let sum=0,F=bases[h][k];for(let i=0;i<a;i++)sum=(sum+F[ij(i,j)]*x[e][i])%p;
        z[h*Y+k]=sum*alpha[h]%p;
      }
      whole.add(z);
   }
 }
 return [c*Y,whole.rank];
}
let tested=0,completed=0,full=0,matrices=0,failed=[];
for(const dims of cases){
 let res=run(...dims);matrices++;if(res[0]<0){res=run(...dims);matrices++;}
 tested++;
 if(res[0]>=0){completed++;if(res[0]===res[1])full++;else failed.push([dims,res]);}
 else failed.push([dims,res]);
}
console.log(JSON.stringify({tested,completed,full,matrices,failed}));
