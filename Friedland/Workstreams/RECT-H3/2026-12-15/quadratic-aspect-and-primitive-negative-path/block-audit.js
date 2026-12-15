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
function run(a,b,c,mode){
 const L=a+b-2,r=Math.ceil(a*b*c/(L+c)),E=a*b-r,s=Math.floor(E/L),Y=E-s*L,kk=L/gcd(L,Y),block=mode===2?kk:c,v=Math.ceil(block*Y/L),n=a*b;
 ok(a>=4&&a<=b&&b<c&&c<(a-1)*(b-1)&&s>=2&&E<(s+1)*(L-s)&&Y>0&&Y<L&&L%Y!==0&&r-s*c>=Math.ceil(c*Y/L)&&(mode===0||c>=2*kk));
 const x=Array.from({length:r},()=>Array.from({length:a},rnd));
 const y=Array.from({length:r},()=>Array.from({length:b},rnd));
 const ij=(i,j)=>i*b+j;
 function product(h,k){const z=new Int32Array(n);for(let i=0;i<a;i++)for(let j=0;j<b;j++)z[ij(i,j)]=x[h][i]*y[k][j]%p;return z;}
 const radial=new Matrix(n);for(let h=0;h<r;h++)radial.add(product(h,h));
 ok(radial.rank===r);
 const bases=[];
 for(let u=0;u<block;u++){
   const mat=new Matrix(n);mat.rows=radial.rows.slice();mat.rank=radial.rank;
   for(let h=u*s;h<(u+1)*s;h++){
     for(let i=0;i<a;i++){let z=new Int32Array(n);for(let j=0;j<b;j++)z[ij(i,j)]=y[h][j];mat.add(z);}
     for(let j=0;j<b;j++){let z=new Int32Array(n);for(let i=0;i<a;i++)z[ij(i,j)]=x[h][i];mat.add(z);}
   }
   let w=((u+c-(mode===0?1:kk))%c)*s;
   for(let k=w;k<w+s;k++)for(let h=w;h<w+s;h++)if(h!==k)mat.add(product(h,k));
   if(mat.rank!==n-Y)return [-1,mat.rank];
   bases.push(mat.kernel());
 }
 const whole=new Matrix(block*Y);
 for(let j0=0;j0<v;j0++){
   const e=s*c+j0,alpha=Array.from({length:block},(_,u)=>Math.max(u*Y,j0*L)<Math.min((u+1)*Y,(j0+1)*L)?1+(rnd()%(p-1)):0);
   for(let i=0;i<a;i++){
      let z=new Int32Array(block*Y);
      for(let h=0;h<block;h++)if(alpha[h])for(let k=0;k<Y;k++){
        let sum=0,F=bases[h][k];for(let j=0;j<b;j++)sum=(sum+F[ij(i,j)]*y[e][j])%p;
        z[h*Y+k]=sum*alpha[h]%p;
      }
      whole.add(z);
   }
   for(let j=0;j<b;j++){
      let z=new Int32Array(block*Y);
      for(let h=0;h<block;h++)if(alpha[h])for(let k=0;k<Y;k++){
        let sum=0,F=bases[h][k];for(let i=0;i<a;i++)sum=(sum+F[ij(i,j)]*x[e][i])%p;
        z[h*Y+k]=sum*alpha[h]%p;
      }
      whole.add(z);
   }
 }
 return [block*Y,whole.rank];
}
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function shape(a,b,c){
 const L=a+b-2,r=Math.ceil(a*b*c/(L+c)),E=a*b-r,s=Math.floor(E/L),Y=E-s*L,J=L-Y,k=L/gcd(L,Y);
 return {L,r,E,s,Y,J,k,slack:r*L-c*E};
}
let rows=[];
const seen=new Set();
function check(dims,mode){
 let out;
 for(let seed=1;seed<=3;seed++){
   state=(0x4ac7fcc8^Math.imul(seed,0x9e3779b1))>>>0;
   out=run(...dims,mode); if(out[0]>0&&out[0]===out[1])return [out[0],out[1],seed];
 }
 return [...out,0];
}
for(const dims of cases){
 const h=shape(...dims),[a,b,c]=dims;
 ok(h.slack===0 && h.Y>=h.s*(h.s-1) && h.J-h.L%h.J > (Math.floor(h.L/h.J)+1)*h.s*(h.s-1));
 const cyclic=check(dims,0);
 const local=c>=2*h.k?check(dims,2):null;
 rows.push({dims,k:h.k,tag:"perfect",cyclic,local});
}
const pool=[];
for(let a=4;a<=16;a++)for(let b=a;b<=36;b++)for(let c=b+1;c<=Math.min(96,(a-1)*(b-1)-1);c++){
 const h=shape(a,b,c);
 if(h.s<2||h.Y<h.s*(h.s-1)||h.L%h.Y===0||h.slack<=0||h.E>=(h.s+1)*(h.L-h.s)||c<2*h.k||c%h.k===0||h.k*h.Y>420)continue;
 pool.push([a,b,c,h.k*h.Y,h.k]);
}
pool.sort((a,b)=>a[3]-b[3]||a[0]-b[0]||a[1]-b[1]||a[2]-b[2]);
for(const [a,b,c] of pool){
 const h=shape(a,b,c),type=[a,h.s,h.k,h.Y].join(",");
 if(seen.has(type))continue;
 seen.add(type);
 const dims=[a,b,c],local=check(dims,2);
 const whole=local[2]>0?check(dims,1):null;
 rows.push({dims,k:h.k,tail:c%h.k,tag:"rounded",local,whole});
 if(seen.size===20)break;
}
const perfect=rows.filter(x=>x.tag==="perfect"),rounded=rows.filter(x=>x.tag==="rounded");
const pass=x=>x&&x[2]>0;
console.log(JSON.stringify({perfect:perfect.length,perfectWhole:perfect.filter(x=>pass(x.cyclic)).length,perfectPrimitive:perfect.filter(x=>x.local).length,perfectPrimitivePass:perfect.filter(x=>pass(x.local)).length,rounded:rounded.length,roundedPrimitivePass:rounded.filter(x=>pass(x.local)).length,roundedWholePass:rounded.filter(x=>pass(x.whole)).length}));
for(const row of rows)console.log(JSON.stringify(row));
