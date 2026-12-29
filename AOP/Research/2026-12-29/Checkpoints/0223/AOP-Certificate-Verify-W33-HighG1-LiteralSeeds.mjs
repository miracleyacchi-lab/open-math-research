// Exact independently reconstructable GF(7) selected physical minor verifier.
// Usage: node Verify.mjs literal.json
//    or node Verify.mjs literal.json.part1 literal.json.part2
// Input is literal canonical data; never regenerate factors. All arrays 0-based.
import fs from "node:fs";
import crypto from "node:crypto";
const raw=process.argv.slice(2).map(path=>fs.readFileSync(path,"utf8")).join("");
const c=JSON.parse(raw),P=7;
if(c.prime!==P)throw Error("wrong field");
const d=c.dimensions, physicalCols=[];
for(let i=0;i<c.fullCount;i++){
  for(let a=0;a<4;a++)for(let j=(a===c.Baxis?0:1);j<d[a];j++)
    physicalCols.push({kind:"full",i,a,j});
}
for(let i=0;i<c.alphaCount;i++)for(let j=0;j<d[c.Aaxis];j++)
  physicalCols.push({kind:"A",i,a:c.Aaxis,j});
if(physicalCols.length!==c.matrixColumns)throw Error("column shape");
const N=d.reduce((x,y)=>x*y,1);
if(N!==c.matrixRows)throw Error("row shape");
const selR=c.selectedRowIndices,selC=c.selectedColumnIndices,n=c.rank;
if(selR.length!==n||selC.length!==n||new Set(selR).size!==n||new Set(selC).size!==n)throw Error("bad minor");
if(selR.some(x=>x<0||x>=N)||selC.some(x=>x<0||x>=physicalCols.length))throw Error("indices");
const bits=Array.from({length:n},(_,i)=>1n<<BigInt(i));
function coord(row){let v=Array(4);for(let a=3;a>=0;a--){v[a]=row%d[a];row=Math.floor(row/d[a]);}return v;}
function value(v,j){
  const col=physicalCols[j];if(v[col.a]!==col.j)return 0;
  const f=col.kind==="full"?c.fullFactors[col.i]:c.alphaFibers[col.i];
  let x=1;for(let a=0;a<4;a++)if(a!==col.a)x=x*f[a][v[a]]%P;return x;
}
const mat=selR.map(k=>{
  const v=coord(k),out=[0n,0n,0n];
  for(let j=0;j<n;j++){const x=value(v,selC[j]);for(let b=0;b<3;b++)if(x>>b&1)out[b]|=bits[j];}
  return out;
});
function add7(x,y){
  // 3-bit binary addition, low-to-high carry; end-around carry gives mod7 (2^3=1).
  // Normalize representation 111 (=7) to 000.
  let s=[],carry=0n;
  for(let j=0;j<3;j++){s[j]=x[j]^y[j]^carry;carry=(x[j]&y[j])|(carry&(x[j]^y[j]));}
  for(let j=0;j<3;j++){const now=s[j];s[j]=now^carry;carry=now&carry;}
  if(carry)throw Error("end-around overflow");
  const seven=s[0]&s[1]&s[2];return s.map(x=>x^seven);
}
function at(row,mask){let x=0;for(let b=0;b<3;b++)if(row[b]&mask)x+=1<<b;return x;}
for(let x=0;x<7;x++)for(let y=0;y<7;y++){
  const enc=z=>Array.from({length:3},(_,b)=>(z>>b&1)?1n:0n);
  if(at(add7(enc(x),enc(y)),1n)!==(x+y)%7)throw Error("GF7 arithmetic");
}
function inverse(x){for(let i=1;i<7;i++)if(x*i%7===1)return i;throw Error("zero inverse");}
let det=1,swaps=0;
for(let j=0;j<n;j++){
  const mask=bits[j];let i=j;while(i<n&&!at(mat[i],mask))i++;
  if(i===n)throw Error("zero selected minor at column "+j);
  if(i!==j){[mat[i],mat[j]]=[mat[j],mat[i]];det=(7-det)%7;swaps++;}
  const pivot=at(mat[j],mask),inv=inverse(pivot);
  det=det*pivot%7;
  const mult=[[0n,0n,0n],mat[j]];
  for(let k=2;k<7;k++)mult[k]=add7(mult[k-1],mat[j]);
  for(let i=j+1;i<n;i++){
    const x=at(mat[i],mask);
    if(x)mat[i]=add7(mat[i],mult[(7-x)*inv%7]);
  }
}
if(det!==c.determinantModPrime)throw Error("det mismatch "+det);
console.log(JSON.stringify({case:c.case,sha256:crypto.createHash("sha256").update(raw).digest("hex"),rows:N,columns:c.matrixColumns,selectedRank:n,det,swaps,pass:true}));
