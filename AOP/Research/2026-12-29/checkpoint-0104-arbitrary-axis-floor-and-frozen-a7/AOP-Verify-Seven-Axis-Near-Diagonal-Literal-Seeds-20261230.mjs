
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
function actualFloorChain(b,c,r,seed=17,includeFactors=false, mode='chain', radius=1){
 const a=7,L=b+5,E=a*b-r,f=E-L,s=(a+b+c-2)*r, ambient=a*b*c;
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


 if(mode==='band'){
  const piv=Array(c*f), indices=[], infos=[], zs=[];
  const used=Math.min(r-c,Math.ceil(c*f/L));
  for(let j=0;j<used;j++){
   const h0=Math.max(0,Math.floor(j*L/f)-radius),h1=Math.min(c,Math.ceil((j+1)*L/f)+radius);
   const coef=Array.from({length:h1-h0},()=>1+next()%(P-1));
   if(includeFactors)zs.push([h0,h1,coef]);
   const [D,DP]=rr(CAt(c+j),E,false);
   if(DP.length!==L)throw Error('band extra true arm rank');
   const start=h0*f,end=h1*f;
   for(const v of D.slice(0,L)){
    const row=new Int32Array(end-start);let z=0;
    for(let h=h0;h<h1;h++)for(const F of maps[h])row[z++]=(dot(v,F)*coef[h-h0])%P;
    for(let z=0;z<row.length;z++){
     const x=row[z];if(!x)continue;
     const coord=start+z, old=piv[coord];
     if(!old){
      const y=invs[x], out=row.slice(z);out[0]=1;for(let k=1;k<out.length;k++)out[k]=out[k]*y%P;
      piv[coord]=out;indices.push(coord);break;
     }
     if(old.length>row.length-z)throw Error('nonmonotone band end');
     row[z]=0;
     for(let k=1;k<old.length;k++)row[z+k]=(row[z+k]+P*P-x*old[k])%P;
    }
   }
   if(includeFactors)infos.push(indices.length);
  }
  const corank=c*f-indices.length,rank=ambient-corank;
  return {b,c,r,L,E,f,ambient,expected:s,rank,corank,seed,summands:indices.length,mode,radius,...(includeFactors?{X,Y,Zsparse:zs,standardThird:c,unusedThirdCount:r-c-used,unusedThirdVector:e(c,0),scalarPivots,pivots:indices,stageSizes:infos}:{})};
 }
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

const cases=[[7,7,18,0],[7,7,19,1],[7,8,19,0],[7,9,21,0],[7,10,22,0],[7,11,23,0],[8,8,21,0],[8,8,22,1],[8,9,22,0],[8,10,24,0],[8,11,25,0],[8,12,26,0],[9,9,24,0],[9,9,25,1],[9,10,26,0],[9,11,27,0],[9,12,29,0],[9,13,30,0],[10,10,28,0],[10,11,29,0],[10,12,31,0],[10,13,32,0],[11,11,31,0],[11,12,33,0],[11,13,34,0],[11,14,35,0],[11,15,37,0],[12,12,34,0],[12,13,36,0],[12,14,37,0],[12,15,39,0],[13,13,38,0],[13,14,39,0],[13,15,41,0],[13,17,44,0],[14,14,41,0],[14,15,43,0],[14,16,44,0],[14,17,46,0],[15,15,45,0],[15,16,46,0],[15,17,48,0],[15,19,51,0],[16,16,48,0],[16,17,50,0],[16,18,51,0],[16,19,53,0],[17,17,51,0],[17,18,53,0],[17,19,55,0],[17,21,58,0],[18,18,55,0],[18,19,57,0],[18,20,58,0],[18,21,60,0],[19,19,58,0],[19,20,60,0],[19,21,62,0],[19,23,65,0],[20,20,62,0],[20,21,63,0],[20,22,65,0],[20,23,67,0],[21,21,65,0],[21,22,67,0],[21,23,69,0],[21,25,72,0],[22,22,69,0],[22,24,72,0],[22,25,74,0],[23,23,72,0],[23,24,74,0],[23,25,75,0],[23,27,79,0],[24,24,76,0],[24,26,79,0],[24,27,81,0],[25,25,79,0],[25,26,81,0],[25,29,86,0],[26,26,83,0],[26,28,86,0],[26,29,87,0],[27,27,86,0],[27,28,88,0],[27,31,93,0],[28,28,89,0],[28,28,90,1],[28,30,93,0],[29,29,93,0],[29,30,95,0],[29,33,99,0],[30,32,100,0],[31,31,100,0],[31,32,102,0],[32,34,107,0],[33,33,107,0],[33,34,109,0],[34,36,114,0],[35,35,114,0],[35,36,116,0],[36,38,121,0],[37,37,121,0],[37,38,123,0],[38,40,128,0],[39,39,128,0],[39,40,130,0],[40,42,135,0],[41,41,135,0],[41,42,136,0],[42,44,142,0],[43,43,142,0],[44,46,149,0],[45,45,149,0],[46,48,156,0],[47,47,156,0],[48,50,163,0],[49,49,163,0],[50,52,170,0],[51,51,170,0],[52,54,177,0],[53,53,177,0],[54,56,184,0],[55,55,184,0],[56,58,191,0],[57,57,191,0],[58,60,198,0],[59,59,198,0],[60,62,205,0],[61,61,205,0],[62,64,212,0],[63,63,212,0],[64,66,219,0],[65,65,219,0],[66,68,226,0],[67,67,226,0],[68,70,233,0],[69,69,233,0],[70,72,240,0],[71,71,240,0],[72,74,246,0],[73,73,247,0],[75,75,254,0],[77,77,261,0],[79,79,268,0],[81,81,275,0],[83,83,282,0],[85,85,289,0],[87,87,295,0]];
const chooseB=(typeof process==="undefined"||!process.argv[2])?0:Number(process.argv[2]);
const good=[];
for(const [b,c,r,isCeil] of cases){
 if(chooseB&&b!==chooseB)continue;
 const z=actualFloorChain(b,c,r,17,!!chooseB,"band",1),expected=Math.min(z.ambient,z.expected);
 if(z.rank!==expected)throw Error('true literal tangent rank mismatch '+[b,c,r,z.rank,expected]);
 if(chooseB)console.log(JSON.stringify(z));
 good.push([b,c,r,isCeil,z.rank,expected,z.corank]);
}
if(!good.length)throw Error('no requested fixture');
console.log(JSON.stringify({PASS:good.length,rows:good}));
