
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
  return {b,c,r,L,E,f,ambient,expected:s,rank,corank,seed,summands:indices.length,mode,radius,...(includeFactors?{X,Y,Zsparse:zs,standardThird:c,scalarPivots,pivots:indices,stageSizes:infos}:{})};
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

const cases=[[7,14,26],[9,16,33],[10,17,37],[11,18,40],[12,19,44],[13,20,47],[14,21,51],[16,23,58],[17,24,62],[18,25,65],[19,26,69],[20,27,72],[21,28,76],[22,29,79],[23,30,83],[24,31,86],[25,32,90],[26,33,93],[27,34,97],[28,35,100],[29,36,104],[30,37,107],[31,38,111],[32,39,114],[34,41,121],[38,45,136],[40,47,143],[42,49,150],[44,51,157],[46,53,164],[48,55,171],[50,57,178],[52,59,185],[54,61,192],[56,63,199],[58,65,206],[60,67,213],[62,69,220],[64,71,227],[66,73,234],[68,75,241],[70,77,248],[72,79,255],[74,81,262],[76,83,269]];
const good=[],bad=[];
const bp=typeof process!=="undefined"&&process.argv.length>2?Number(process.argv[2]):0;
for(const [b,c,r] of cases){if(bp&&b!==bp)continue;const z=actualFloorChain(b,c,r,17,!!bp,"band",1); if(bp)console.log(JSON.stringify(z));(z.rank===z.expected?good:bad).push([b,c,r,z.rank,z.expected,z.corank]); if((good.length+bad.length)%10===0)console.error("checked "+(good.length+bad.length)+" bad="+bad.length);}
console.log(JSON.stringify({n:good.length,good,bad}));