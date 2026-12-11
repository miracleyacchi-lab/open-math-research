// Retained torus source only; exact small-integer GF(1009) arithmetic.
// node verify.mjs path/to/TorusAnchor13_258.lean [--emit]
// --emit generates transient certificates on stdout; do not commit that output.
import fs from 'node:fs';
import crypto from 'node:crypto';
function audit(src, emit=false) {
  const P=1009,M=1022117,a=13,h=6,n=8,k=4,q=126;
  const check=(x,msg)=>{if(!x)throw Error(msg)};
  const marks=src.match(/marks := #\[([\s\S]*?)\]/)[1].match(/\d+/g).map(Number);
  const pure=src.match(/pure := #\[([\s\S]*?)\]/)[1].match(/\d+/g).map(Number);
  check(marks.length===100&&pure.length===377,"source dimensions");
  const mod=x=>(x%P+P)%P;
  function pow(x,e,p=P){let v=1;while(e){if(e%2)v=v*x%p;x=x*x%p;e=Math.floor(e/2)}return v}
  const ex=u=>u<13?36*u:u>=15&&u<21?6*(u-15):u>=23?u-23:0;
  const ys=j=>j<2?0:6*(j-2),zs=j=>j<2?0:j-2;
  for(let t=0;t<k;t++)for(let u=0;u<25;u++)check(marks[t*25+u]===Number(u===t||u===13+t||u===19+t),"fixed coordinate marks");
  const coords=[];for(let i=0;i<a;i++){for(let j=0;j<2;j++)for(let l=0;l<n;l++)coords.push([i,j,l]);for(let j=2;j<n;j++)for(let l=0;l<2;l++)coords.push([i,j,l])}
  const nb=coords.length;for(let i=0;i<a;i++)for(let j=2;j<n;j++)for(let l=2;l<n;l++)coords.push([i,j,l]);
  const nc=coords.length-nb,weights=coords.map(([i,j,l])=>36*i+ys(j)+zs(l)),rowWeight=[];
  function local(b){
    const f=Array.from({length:29},(_,u)=>pow(11,b*ex(u),M));
    const p=pure.map((v,i)=>(v*f[i%29]%M)%P),rows=[];
    for(let t=0;t<a;t++)for(let arm=0;arm<29;arm++){
      if(b===0)rowWeight.push(-(arm<a?36*arm:arm<a+n?ys(arm-a):zs(arm-a-n)));
      rows.push(Int32Array.from(coords,([i,j,l])=>{const x=p[t*29+i],y=p[t*29+a+j],z=p[t*29+a+n+l];return (arm<a?(arm===i?y*z:0):arm<a+n?(arm-a===j?x*z:0):(arm-a-n===l?x*y:0))%P}))
    }
    for(let t=0;t<k;t++)for(let arm=0;arm<4;arm++){
      if(b===0)rowWeight.push(-(36*t+(arm<2?t:6*t)));
      rows.push(Int32Array.from(coords,([i,j,l])=>{const x=marks[t*25+i],y=j<2?0:marks[t*25+13+j-2],z=l<2?0:marks[t*25+19+l-2];return arm<2?(j===arm?x*z:0):(l===arm-2?x*y:0)}))
    }
    return rows
  }
  const A=local(0),nr=A.length;
  check(nb===364&&nc===468&&nr===393,"literal sizes");
  let transport=0;
  for(let b=0;b<q;b++){
    const L=b===0?A:local(b),d=weights.map(w=>pow(11,b*w)),u=rowWeight.map(w=>pow(11,((b*w)%1008+1008)%1008));
    for(let i=0;i<nr;i++)for(let j=0;j<nb+nc;j++){check(L[i][j]===A[i][j]*u[i]%P*d[j]%P,"actual row/column transport");transport++}
  }
  const E=A.map(r=>r.slice()),U=Array.from({length:nr},(_,i)=>Int32Array.from({length:nr},(_,j)=>+(i===j))),ord=Array.from({length:nr},(_,i)=>i);
  let borderDet=1;
  for(let j=0;j<nb;j++){
    let s=j;while(s<nr&&!E[s][j])s++;check(s<nr,"border deficient");
    [E[j],E[s]]=[E[s],E[j]];[U[j],U[s]]=[U[s],U[j]];[ord[j],ord[s]]=[ord[s],ord[j]];
    const v=E[j][j],iv=pow(v,P-2);borderDet=borderDet*v%P;
    for(let k=j;k<nb+nc;k++)E[j][k]=E[j][k]*iv%P;
    for(let k=0;k<nr;k++)U[j][k]=U[j][k]*iv%P;
    for(let i=j+1;i<nr;i++){
      const z=E[i][j];if(!z)continue;
      for(let k=j;k<nb+nc;k++)E[i][k]=mod(E[i][k]-z*E[j][k]);
      for(let k=0;k<nr;k++)U[i][k]=mod(U[i][k]-z*U[j][k]);
    }
  }
  const live=[];for(let i=nb;i<nr;i++)if(E[i].slice(nb).some(x=>x!==0))live.push(i);
  const R=live.map(i=>E[i].slice(nb)),Q=live.map(i=>U[i]);
  check(R.length===3,"three residual rows");
  let products=0;
  for(let i=0;i<Q.length;i++)for(let j=0;j<nb+nc;j++){
    let s=0;for(let k=0;k<nr;k++)s=(s+Q[i][k]*A[k][j])%P;
    check(s===(j<nb?0:R[i][j-nb]),"direct residual product");products++;
  }
  const C=[];for(let t=0;t<k;t++)for(let arm=0;arm<25;arm++)C.push(Int32Array.from(coords.slice(nb),([i,j,l])=>{const x=marks[t*25+i],y=marks[t*25+13+j-2],z=marks[t*25+19+l-2];return arm<13?(arm===i?y*z:0):arm<19?(arm-13===j-2?x*z:0):(arm-19===l-2?x*y:0)}));
  const killed=new Set();for(const row of C){const nz=[];for(let j=0;j<nc;j++)if(row[j])nz.push(j);check(nz.length===1&&row[nz[0]]===1,"core coordinate row");killed.add(nz[0])}
  const free=Array.from({length:nc},(_,i)=>i).filter(i=>!killed.has(i));check(killed.size===92&&free.length===376,"core complement");
  const W=free.map(j=>weights[nb+j]),all=[];
  for(let b=0;b<q;b++){const d=W.map(w=>pow(11,b*w));for(let t=0;t<3;t++)all.push(Int32Array.from(free,(j,i)=>R[t][j]*d[i]%P))}
  const basis=new Map(),chosen=[];
  for(let i=0;i<all.length;i++){
    const row=all[i].slice();
    for(let j=0;j<free.length;j++){
      const z=row[j];if(!z)continue;
      if(basis.has(j)){const v=basis.get(j);for(let k=j;k<free.length;k++)row[k]=mod(row[k]-z*v[k])}
      else{const inv=pow(z,P-2);for(let k=j;k<free.length;k++)row[k]=row[k]*inv%P;basis.set(j,row);chosen.push(i);break}
    }
  }
  check(basis.size===376,"core quotient rank");
  function det(input){
    const A=input.map(r=>Int32Array.from(r));const n=A.length;let d=1,scale=1;
    for(let j=0;j<n;j++){let s=j;while(s<n&&!A[s][j])s++;if(s===n)return 0;if(s!==j){[A[s],A[j]]=[A[j],A[s]];d=mod(-d)}
      const v=A[j][j];d=d*v%P;for(let i=j+1;i<n;i++){const z=A[i][j];if(z){for(let k=j;k<n;k++)A[i][k]=mod(v*A[i][k]-z*A[j][k]);scale=scale*v%P}}}
    return d*pow(scale,P-2)%P
  }
  const B=ord.slice(0,nb).map(i=>A[i].slice(0,nb)),S=chosen.map(i=>all[i]);
  const detB=det(B),detS=det(S);check(detB===borderDet&&detB!==0&&detS!==0,"independent determinants");
  const summary={transport,baseBorder:nb,baseRows:nr,coreColumns:nc,residualRows:R.length,residualProductEntries:products,killedCore:killed.size,quotientColumns:free.length,quotientRows:all.length,selectedRows:chosen.length,detB,detS,lastBlock:Math.floor(chosen[chosen.length-1]/3)};
  if(emit)return {summary,borderRows:ord.slice(0,nb),Q:Q.map(x=>Array.from(x)),R:R.map(x=>Array.from(x)),free,chosen,B:B.map(x=>Array.from(x)),S:S.map(x=>Array.from(x))};
  return summary
}
const source=fs.readFileSync(process.argv[2]);
const blob=crypto.createHash('sha1').update('blob '+source.length+'\0').update(source).digest('hex');
if(blob!=='be7e7033b89452dc7417d99b4ee2b799a44cd212')throw Error('unexpected retained source blob '+blob);
console.log(JSON.stringify(audit(source.toString('utf8'),process.argv.includes('--emit'))));
