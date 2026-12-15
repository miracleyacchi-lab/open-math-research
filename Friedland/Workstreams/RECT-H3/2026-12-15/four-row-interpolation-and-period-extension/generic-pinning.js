// Exact normal-matrix replay for generic pinning (not proof by sampling).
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

let seed=0x419aef20;
const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p;};
function mul(f,z){
 const h=Array(f.length+1).fill(0);
 for(let i=0;i<f.length;i++){h[i]=norm(h[i]-z*f[i]);h[i+1]=norm(h[i+1]+f[i]);}
 return h;
}
function evalAt(f,z){let x=0;for(let i=f.length-1;i>=0;i--)x=(x*z+f[i])%p;return x;}
function run(s,a,k,v){
 const g=a-s-1,support=Array.from({length:v},(_,j)=>Array.from({length:k},(_,i)=>i).filter(i=>Math.max(j*k,i*v)<Math.min((j+1)*k,(i+1)*v)));
 const pin=Array(v).fill(-1),occupied=Array(k).fill(-1);
 function match(j,seen){
   for(let i of support[j])if(i!==omit&&!seen[i]){seen[i]=1;if(occupied[i]===-1||match(occupied[i],seen)){occupied[i]=j;pin[j]=i;return true;}}
   return false;
 }
 const omit=Array.from({length:k},(_,i)=>i).find(i=>support.filter(S=>S.includes(i)).length===2);
 ok(omit!==undefined);
 for(let j=0;j<v;j++)ok(match(j,new Uint8Array(k)));
 const u=Array.from({length:k},(_,i)=>{const z=[1];for(let d=1;d<=s;d++)z.push(z[d-1]*(i+1)%p);return z;});
 const non=Array.from({length:k},()=>[]);
 for(let j=0;j<v;j++)for(let i of support[j])if(i!==pin[j])non[i].push(j);
 const q=Math.max(...non.map(x=>x.length)),e=non.reduce((t,x)=>t+x.length,0);
 ok(s*k+v>a&&q<=g&&e<=(s+1)*g&&support.every(x=>x.length<=s+2-q&&x.length<=s+1));
 let forms;
 do{
   forms=Array.from({length:v},(_,j)=>{
      let z=Array.from({length:s-support[j].length+2},rng);
      for(let i of support[j])if(i!==pin[j])z=mul(z,i+1);
      return z;
   });
 }while(forms.some((w,j)=>evalAt(w,pin[j]+1)===0)||non.some(L=>{
   const M=new Matrix(s);for(let j of L)M.add(Int32Array.from(forms[j].slice(1)));return M.rank!==L.length;
 }));
 const loads=Array(g).fill(0),jac=new Matrix((s+1)*g);
 for(let i=0;i<k;i++){
    const L=non[i],colors=Array.from({length:g},(_,i)=>i).sort((a,b)=>loads[a]-loads[b]||a-b).slice(0,L.length);
    colors.forEach(t=>loads[t]++);
    const F=new Matrix(s+g);
    for(let h=0;h<L.length;h++){
       const row=new Int32Array(s+g);row.set(forms[L[h]].slice(1));row[s+colors[h]]=p-1;F.add(row);
    }
    ok(F.rank===L.length&&F.rows.slice(s).every(z=>z===null));
    const X=Array.from({length:s},()=>new Int32Array(g));
    for(let j=s-1;j>=0;j--)if(F.rows[j]){
       const row=F.rows[j];
       for(let l=0;l<g;l++){
          let z=row[s+l];for(let h=j+1;h<s;h++)z=norm(z-row[h]*X[h][l]);X[j][l]=z;
       }
    }
    for(let h=0;h<L.length;h++){
       const w=forms[L[h]],row=new Int32Array((s+1)*g);
       for(let z=0;z<g;z++){
         let v0=0;for(let j=0;j<s;j++)v0=norm(v0-w[j+1]*X[j][z]);
         ok(v0===(z===colors[h]?1:0));
         for(let j=0;j<=s;j++)row[j*g+z]=u[i][j]*v0%p;
       }
       jac.add(row);
    }
 }
 ok(jac.rank===e);
 return {s,a,k,v,q,nonpin:e,jacobian:jac.rank,planeParameters:g*(s+1)};
}
const cases=[[10,21,25,16],[10,21,67,43],[11,23,83,51],[14,29,137,89]];
console.log(JSON.stringify(cases.map(c=>run(...c))));
