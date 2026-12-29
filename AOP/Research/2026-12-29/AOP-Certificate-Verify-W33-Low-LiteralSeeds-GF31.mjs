// Run: node Verify.mjs literal.json [literal.json.part2 ...]
// Concatenate exact compact raw chunks in manifest order; no regenerated factors.
import fs from "node:fs";
import crypto from "node:crypto";
const raw=process.argv.slice(2).map(f=>fs.readFileSync(f,"utf8")).join(""),c=JSON.parse(raw),P=31,K=5;
if(c.prime!==P)throw Error("field");
const d=c.dimensions,cols=[];
for(let i=0;i<c.fullCount;i++)for(let a=0;a<4;a++)for(let j=(a===c.Baxis?0:1);j<d[a];j++)cols.push({kind:"full",i,a,j});
for(let i=0;i<c.alphaCount;i++)for(let j=0;j<d[c.Aaxis];j++)cols.push({kind:"A",i,a:c.Aaxis,j});
const N=d.reduce((x,y)=>x*y,1),selR=c.selectedRowIndices,selC=c.selectedColumnIndices,n=c.rank;
if(N!==c.matrixRows||cols.length!==c.matrixColumns||selR.length!==n||selC.length!==n||new Set(selR).size!==n||new Set(selC).size!==n)throw Error("minor schema");
if(selR.some(x=>x<0||x>=N)||selC.some(x=>x<0||x>=cols.length))throw Error("index");
for(let point of c.fullFactors)if(point.some((f,i)=>f.length!==d[i]||!f[0]))throw Error("full pivot");
for(let fiber of c.alphaFibers)for(let a=0;a<4;a++)if(a!==c.Aaxis&&(!fiber[a]||fiber[a].length!==d[a]||!fiber[a].some(Boolean)))throw Error("fiber label");
const bit=Array.from({length:n},(_,i)=>1n<<BigInt(i));
function coord(row){let v=Array(4);for(let a=3;a>=0;a--){v[a]=row%d[a];row=Math.floor(row/d[a]);}return v;}
function value(v,j){const col=cols[j];if(v[col.a]!==col.j)return 0;const f=col.kind==="full"?c.fullFactors[col.i]:c.alphaFibers[col.i];let x=1;for(let a=0;a<4;a++)if(a!==col.a)x=x*f[a][v[a]]%P;return x;}
const mat=selR.map(k=>{let v=coord(k),out=Array(K).fill(0n);for(let j=0;j<n;j++){let x=value(v,selC[j]);for(let b=0;b<K;b++)if(x>>b&1)out[b]|=bit[j];}return out;});
function add31(x,y){
 let s=[],carry=0n;
 for(let j=0;j<K;j++){s[j]=x[j]^y[j]^carry;carry=(x[j]&y[j])|(carry&(x[j]^y[j]));}
 for(let j=0;j<K;j++){let z=s[j];s[j]=z^carry;carry=z&carry;}
 if(carry)throw Error("end-around overflow");
 let all=s[0];for(let j=1;j<K;j++)all&=s[j];
 return s.map(x=>x^all);
}
function at(row,b){let v=0;for(let j=0;j<K;j++)if(row[j]&b)v+=1<<j;return v}
for(let x=0;x<P;x++)for(let y=0;y<P;y++){let enc=v=>Array.from({length:K},(_,j)=>v>>j&1?1n:0n);if(at(add31(enc(x),enc(y)),1n)!==(x+y)%P)throw Error("GF31 digit addition")}
function inverse(x){for(let i=1;i<P;i++)if(x*i%P===1)return i;throw Error("zero inverse");}
let det=1,swaps=0;
for(let j=0;j<n;j++){
 const b=bit[j];let i=j;while(i<n&&!at(mat[i],b))i++;
 if(i===n)throw Error("zero selected minor "+j);
 if(i!==j){[mat[i],mat[j]]=[mat[j],mat[i]];det=(P-det)%P;swaps++;}
 const pivot=at(mat[j],b),q=inverse(pivot);det=det*pivot%P;
 let mult=[Array(K).fill(0n),mat[j]];for(let k=2;k<P;k++)mult[k]=add31(mult[k-1],mat[j]);
 for(let i=j+1;i<n;i++){const x=at(mat[i],b);if(x)mat[i]=add31(mat[i],mult[(P-x)*q%P]);}
}
if(det!==c.determinantModPrime)throw Error("selected determinant mismatch "+det);
if(c.projectedRepair){
 let R=c.projectedRepair;
 function denseDet(A){A=A.map(r=>r.slice());let res=1;for(let j=0;j<A.length;j++){let i=j;while(i<A.length&&!A[i][j])i++;if(i===A.length)return 0;if(i!==j){[A[i],A[j]]=[A[j],A[i]];res=(P-res)%P;}let v=A[j][j],q=inverse(v);res=res*v%P;for(let i=j+1;i<A.length;i++){let t=A[i][j]*q%P;A[i]=A[i].map((x,k)=>(x-t*A[j][k]+P*P)%P);}}return res;}
 let M=R.C0.map((row,i)=>row.map((x,j)=>(x+R.increment*R.C1[i][j])%P));
 if(denseDet(R.C0)!==0||denseDet(M)!==R.quotientDet||c.alphaFibers[R.fiber][c.Baxis][R.Bdirection]!==R.newEntry)throw Error("repair diagnostic");
}
console.log(JSON.stringify({case:c.case,sha256:crypto.createHash("sha256").update(raw).digest("hex"),rows:N,columns:c.matrixColumns,selectedRank:n,det,swaps,pass:true}));
