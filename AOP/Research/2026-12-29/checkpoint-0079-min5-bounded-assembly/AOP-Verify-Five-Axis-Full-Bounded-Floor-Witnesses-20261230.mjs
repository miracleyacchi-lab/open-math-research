import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
// Seed fixed per accepted tuple. This tool never searches for a seed/mode or guesses which rows are scarce.
// Replay: node AOP-Verify-Five-Axis-Full-Bounded-Floor-Witnesses-20261230.mjs inputs.json [b c [--literal]]

const P=1009, mod=x=>((x%P)+P)%P;
const invs=Array.from({length:P},(_,i)=>{if(i===0)return 0;let z=1,n=P-2;while(n){if(n&1)z=z*i%P;i=i*i%P;n>>=1;}return z});
const e=(n,i)=>Array.from({length:n},(_,j)=>+(i===j));
function rr(A,n,copy=true) {
 if(copy)A=A.map(r=>Int32Array.from(r,mod));
 const I=[]; let i=0;
 for(let j=0;j<n&&i<A.length;j++){
  let k=i;while(k<A.length&&!A[k][j])k++;
  if(k===A.length)continue;
  [A[i],A[k]]=[A[k],A[i]];
  const S=A[i],x=invs[S[j]];
  S[j]=1;for(let l=j+1;l<n;l++)S[l]=(S[l]*x)%P;
  for(let h=0;h<A.length;h++)if(h!==i){const R=A[h],v=R[j];if(!v)continue;R[j]=0;for(let l=j+1;l<n;l++)R[l]=(R[l]+P*P-v*S[l])%P;}
  I.push(j);i++;
 }
 return [A,I];
}
function nul(A,n,copy=true){
 const [M,I]=rr(A,n,copy), J=new Set(I);
 const F=[];for(let j=0;j<n;j++)if(!J.has(j)){const v=new Int32Array(n);v[j]=1;for(let h=0;h<I.length;h++)v[I[h]]=mod(-M[h][j]);F.push(v);}
 return [F,I];
}
const dot=(x,y)=>{let z=0;for(let j=0;j<x.length;j++)z+=x[j]*y[j];return z%P;};
function actualFloorChain(b,c,r,seed=17,includeFactors=false, mode='chain'){
 const a=5,L=b+3,E=a*b-r,f=E-L,s=(a+b+c-2)*r, ambient=a*b*c;
 if(c>r||f<=0||r>a*b)throw Error("out of actual core scope");
 let h=seed;const next=()=>{h=h*48271%2147483647;return h%P;};const vec=n=>Array.from({length:n},next);
 const X=Array.from({length:r},()=>vec(a)),Y=Array.from({length:r},()=>vec(b));
 if([...X,...Y].some(v=>!v.some(Boolean)))throw Error("zero pair factor");
 const [V,scalarPivots]=nul(X.map((x,i)=>x.flatMap(v=>Y[i].map(w=>v*w%P))),a*b);
 if(V.length!==E)throw Error("scalar actual rank");
 function CAt(i){
  const C=Array.from({length:a+b},()=>new Int32Array(E));const x=X[i],y=Y[i];
  for(let k=0;k<E;k++){
   const form=V[k];
   for(let q=0;q<a;q++){let z=0;for(let j=0;j<b;j++)z+=y[j]*form[q*b+j];C[q][k]=z%P;}
   for(let j=0;j<b;j++){let z=0;for(let q=0;q<a;q++)z+=x[q]*form[q*b+j];C[a+j][k]=z%P;}
  }
  return C;
 }
 const val=(x,forms)=>forms.map(y=>dot(x,y));
 const maps=Array.from({length:c},(_,i)=>nul(CAt(i),E,false)[0]);
 if(maps.some(M=>M.length!==f))throw Error("normal actual rank");

 if(mode==='dense'){
  const tail=Array.from({length:r-c},()=>vec(c));
  if(tail.some(z=>!z.some(Boolean)))throw Error('zero dense third factor');
  const rows=[];
  for(let j=0;j<r-c;j++){
   const [Rd,piv0]=rr(CAt(c+j),E,false);
   if(piv0.length!==L)throw Error('ordinary actual rank');
   for(const s of Rd.slice(0,L)){
    let pos=0,R=new Int32Array(c*f);
    for(let k=0;k<c;k++){
     const scale=tail[j][k];
     if(scale)for(const F of maps[k])R[pos++]=(dot(s,F)*scale)%P;else pos+=f;
    }
    rows.push(R);
   }
  }
  const pivots=[];let i=0;
  for(let j=0;j<c*f&&i<rows.length;j++){
   let k=i;while(k<rows.length&&!rows[k][j])k++;
   if(k===rows.length)continue;
   [rows[i],rows[k]]=[rows[k],rows[i]];const S=rows[i],x=invs[S[j]];
   S[j]=1;for(let l=j+1;l<c*f;l++)S[l]=(S[l]*x)%P;
   for(let h=i+1;h<rows.length;h++){const R=rows[h],v=R[j];if(!v)continue;R[j]=0;for(let l=j+1;l<c*f;l++)R[l]=(R[l]+P*P-v*S[l])%P;}
   pivots.push(j);i++;
  }
  const corank=c*f-pivots.length,rank=ambient-corank;
  return {b,c,r,L,E,f,ambient,expected:s,rank,corank,seed,summands:pivots.length,mode,...(includeFactors?{X,Y,Z:Array.from({length:c},(_,i)=>e(c,i)).concat(tail),scalarPivots,pivots}:{})};
 }
 let carry=[],locked=0,summands=0, j=0;
 let stages=[];
 for(;j<r-c;j++){
  const left=j*L,right=(j+1)*L,start=Math.ceil(left/f),end=Math.ceil(right/f);
  if(end>c)throw Error("unexpected interval outside selected slices");
  // Every old combination can meet a future row only through the single straddling slice.
  const actual=[...carry];let at=0;
  for(let k=start;k<end;k++){if(k===end-1)at=actual.length;actual.push(...maps[k]);}
  if(start===end)at=0;
  const D=CAt(c+j);
  const sys=D.map(row=>Int32Array.from(val(row,actual)));
  const [ker,piv]=nul(sys,actual.length,false);
  summands+=piv.length;
  let N=[];
  if(right%f){
   const projected=ker.map(v=>{
    const out=new Int32Array(E);
    for(let i=at;i<actual.length;i++)if(v[i])for(let k=0;k<E;k++)out[k]+=v[i]*actual[i][k];
    for(let k=0;k<E;k++)out[k]%=P;
    return out;
   });
   const [mat,pi]=rr(projected,E,false);N=mat.slice(0,pi.length);
  }
  if(includeFactors)stages.push([j,actual.length,piv.length,ker.length,N.length,piv]);
  locked+=ker.length-N.length;carry=N;
 }
 const corank=locked+carry.length+(c-Math.ceil(j*L/f))*f;
 if(corank!==c*f-summands)throw Error("chain identity");
 const rank=ambient-corank;
 const Z=includeFactors?Array.from({length:r},(_,i)=>i<c?e(c,i):Array.from({length:c},(_,k)=>+(k*f<(i-c+1)*L&&(i-c)*L<(k+1)*f))):undefined;
 if(Z?.some(z=>!z.some(Boolean)))throw Error("zero third factor");
 return {b,c,r,L,E,f,ambient,expected:s,rank,corank,seed,summands,stages,...(includeFactors?{X,Y,Z,scalarPivots}:{})};
}

const file=process.argv[2];
if(!file)throw Error('provide accepted input JSON');
const input=JSON.parse(readFileSync(file,'utf8'));
const rows=input.seam.concat(input.frontier);
if(input.seam.length!==46||input.frontier.length!==701||rows.filter(x=>x.mode==='dense').length!==33)throw Error('shape');
const chosen=process.argv.length>=5?rows.filter(x=>x.b===Number(process.argv[3])&&x.c===Number(process.argv[4])):rows;
const printLiteral=process.argv.includes('--literal');
if(!chosen.length)throw Error('no selected fixture');
const summary=[];
for(const x of chosen){
 const {a,b,c,r,E,seed,mode}=x;
 if(a!==5||r!==Math.floor(5*b*c/(b+c+3))||E!==5*b-r||seed!==17||!(mode==='chain'||mode==='dense'))throw Error('invalid accepted fixture');
 const z=actualFloorChain(b,c,r,seed,printLiteral,mode);
 if(z.rank!==z.expected||z.rank!==r*(b+c+3)||z.corank!==5*b*c-z.expected)throw Error('actual tangent mismatch '+JSON.stringify({x,z}));
 if(printLiteral){
   const raw=JSON.stringify(z);
   console.log(raw);
   console.error('LITERAL_JSON_SHA256 '+createHash('sha256').update(raw+"\n").digest('hex'));
 }
 summary.push([b,c,r,mode,z.rank,z.corank,z.summands]);
}
console.error('PASS '+chosen.length);
if(!printLiteral)console.log(JSON.stringify(summary));
