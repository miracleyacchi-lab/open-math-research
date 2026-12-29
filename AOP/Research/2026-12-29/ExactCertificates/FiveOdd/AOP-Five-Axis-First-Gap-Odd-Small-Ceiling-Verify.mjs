// Exact GF1009 replay of fixed literal original tangent minor rows.
// node AOP-Five-Axis-First-Gap-Odd-Small-Ceiling-Verify.mjs AOP-Five-Axis-First-Gap-Odd-Small-Ceiling.json
import fs from 'node:fs';
const P=1009,mod=x=>(x%P+P)%P;
function pow(a,k){let x=1;while(k){if(k&1)x=x*a%P;a=a*a%P;k>>=1}return x;}
const basis=(d,j)=>Array.from({length:d},(_,i)=>+(i===j));
const kron3=(x,y,z)=>x.flatMap(a=>y.flatMap(b=>z.map(c=>a*b*c%P)));
const req=(x,s)=>{if(!x)throw Error(s)};
const cases=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
for (const C of cases){let [a,b,c]=C.dims;req(a===5&&c===b+4&&C.r===(5*b+3)/2,'format');req(C.points.length===C.r,'count');
 const rows=C.points.flatMap(p=>{req(p.length===3&&p.every((x,i)=>x.length===C.dims[i]&&x[0]===1),'literal point');return [kron3(...p),...p.flatMap((v,ax)=>Array.from({length:v.length-1},(_,j)=>kron3(...p.map((v,i)=>i===ax?basis(v.length,j+1):v))))]});
 const N=a*b*c;req(C.minorRows.length===N&&new Set(C.minorRows).size===N&& C.minorCols.length===N&&new Set(C.minorCols).size===N,'minor size');
 let A=C.minorRows.map(i=>C.minorCols.map(j=>rows[i][j])),det=1;
 for(let j=0;j<N;j++){let p=A[j][j];req(p===C.pivots[j]&&p!==0,'pivot mismatch');det=det*p%P;let inv=pow(p,P-2);for(let k=j;k<N;k++)A[j][k]=A[j][k]*inv%P;
 for(let i=j+1;i<N;i++){let u=A[i][j];if(u)for(let k=j;k<N;k++)A[i][k]=mod(A[i][k]-u*A[j][k])}}
 req(det===C.det&&det!==0,'det mismatch');console.log('PASS',C.dims,'r',C.r,'rank',N,'det',det);
}