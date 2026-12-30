// Exact reduced polynomial regression, no ambient Jacobian or format sweep.
// Reproduce the 7x7 owner/coker matrix in GF(1009), with the frozen true graph words.
const p=1009,H=7,n=45,d=51,G=[1,2,3,4,5,6,7];
const words=[[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1],[1,0,0,1],[0,1,0,1],[0,0,1,1],[0,0,0,0]];
const norm=x=>((x%p)+p)%p;
function pow(x,e){let a=1;for(;e;e>>=1,x=norm(x*x))if(e&1)a=norm(a*x);return a}
function remP(poly){let a=poly.map(norm);while(a.length>H){let x=a.pop(),idx=a.length-H;for(let k=0;k<H;k++)a[idx+k]=norm(a[idx+k]-x);}while(a.length<H)a.push(0);return a}
function mul(a,b){let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=norm(c[i+j]+a[i]*b[j]);return remP(c)}
let A=[],cur=1;for(let i=0;i<n;i++){A.push(cur);cur=norm(cur*2)}
let owner=[];for(let j=0;j<4;j++){let R=words.map((v,i)=>norm(words[(i+7)%8][j]-v[j]));owner.push(mul(A,R))}
let repair=[];for(let r=0;r<3;r++){let poly=Array(H*(G.length-1)+r+1).fill(0);for(let k=0;k<G.length;k++)poly[k*H+r]=G[k];repair.push(remP(poly))}
function detMat(cols){let a=Array.from({length:H},(_,i)=>cols.map(c=>c[i]));let det=1,pivots=[];for(let k=0;k<H;k++){let i=k;while(i<H&&!a[i][k])i++;if(i===H)return{det:0,pivots};if(i!==k){[a[i],a[k]]=[a[k],a[i]];det=norm(-det)}let u=a[k][k];pivots.push({row:i,pivot:u});det=norm(det*u);let inv=pow(u,p-2);for(let j=k+1;j<H;j++){let c=norm(a[j][k]*inv);for(let l=k;l<H;l++)a[j][l]=norm(a[j][l]-c*a[k][l])}}return {det,pivots}}
function trim(a){while(a.length&&a[a.length-1]===0)a.pop();return a}
function rem(a,b){a=a.slice();const inv=pow(b[b.length-1],p-2);while(a.length>=b.length){let k=a.length-b.length,c=norm(a[a.length-1]*inv);for(let j=0;j<b.length;j++)a[j+k]=norm(a[j+k]-c*b[j]);trim(a)}return a}
let F=Array(d+1).fill(0);G.forEach((x,i)=>F[i]=x);F[d]=1;
let a=F,b=trim(F.slice(1).map((x,i)=>norm(x*(i+1)))),degrees=[];
while(b.length){let r=rem(a,b);degrees.push([a.length-1,b.length-1,r.length-1]);a=b;b=r}
const det=detMat([...owner,...repair]);
if(det.det!==804||a.length!==1||a[0]!==445)throw new Error("exact replay mismatch");
console.log(JSON.stringify({owner,repair,...det,privateGcd:{degree:a.length-1,constant:a[0],degrees}},null,2));
