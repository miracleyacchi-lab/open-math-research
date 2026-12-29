// Independent direct ambient GF(1009) normal replay; input raw JSON file as argv[2].
import fs from 'node:fs';
const raw=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const p=1009n,m=x=>(x%p+p)%p,inv=x=>{let y=1n,a=x,e=p-2n;while(e){if(e&1n)y=m(y*a);a=m(a*a);e>>=1n}return y};
function elim(rows){const A=rows.map(r=>r.map(BigInt)),piv=[];let rr=0,det=1n;for(let j=0;j<A[0].length&&rr<A.length;j++){let i=rr;while(i<A.length&&!A[i][j])i++;if(i===A.length)continue;if(i!==rr){[A[i],A[rr]]=[A[rr],A[i]];det=m(-det)}const w=A[rr][j];det=m(det*w);const z=inv(w);A[rr]=A[rr].map(x=>m(x*z));for(let i=0;i<A.length;i++)if(i!==rr){const k=A[i][j];A[i]=A[i].map((x,b)=>m(x-k*A[rr][b]))}piv.push(j);rr++}return {A,piv,det:String(det)}}
const v=(z,der=-1)=>Array.from({length:32},(_,mask)=>{if(der>=0&&!(mask&(1<<der)))return 0n;let v=1n;for(let i=0;i<5;i++)if(i!==der&&(mask&(1<<i)))v=m(v*BigInt(z[i]));return v});
const R=[[1n,...Array(31).fill(0n)],...raw.marks.map(z=>v(z))];const M=[],rows=[];
for(let i=0;i<13;i++){const full=[...R,...Array.from({length:5},(_,d)=>v(raw.marks[i],d))];const E=elim(full);const free=Array.from({length:32},(_,j)=>j).filter(j=>!E.piv.includes(j));if(free.length!==1)throw Error("normal dim");const f=free[0],n=Array(32).fill(0n);n[f]=1n;E.piv.forEach((j,a)=>n[j]=m(-E.A[a][f]));const er=full.map(row=>m(row.reduce((s,x,j)=>s+BigInt(x)*n[j],0n)));if(er.some(Boolean))throw Error("not normal");M.push(n.slice(1,14).map((x,j)=>m(x*R[i+1][j+1])));rows.push({label:i+1,rank:E.piv.length,free:f})}
const out={field:1009,radialRank:elim(R).piv.length,normalRows:rows,minorRank:elim(M).piv.length,detDirectAmbientNormalization:elim(M).det};
if(out.radialRank!==26||out.minorRank!==13||out.detDirectAmbientNormalization!=="498")throw Error("unexpected witness");
console.log(JSON.stringify(out,null,2));
