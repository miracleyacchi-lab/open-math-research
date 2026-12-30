// Exact fixed-format local tangent rank diagnostic; no dimension sweep.
// Input R is the immutable PureKernel-FixedInputAndRank.json.
function runLocal(R) {
 const P=R.prime,m=R.m,S=R.dims.reduce((r,x)=>r+x-1,0),q=R.q,p=R.p;
 function mod(x){return ((x%P)+P)%P}
 function assert(c,msg){if(!c)throw Error(msg)}
 function pow(a,n){let r=1;while(n){if(n%2)r=mod(r*a);a=mod(a*a);n=Math.floor(n/2)}return r}
 function inverse(a){assert(a!==0,"zero inverse");return pow(a,P-2)}
 function rootPoly(js,i){let p=[1];for(let j of js){let x=R.nodes[i][j],a=Array(p.length+1).fill(0);for(let l=0;l<p.length;l++){a[l]=mod(a[l]-x*p[l]);a[l+1]=mod(a[l+1]+p[l])}p=a}return p}
 function ev(p,x){let r=0;for(let j=p.length-1;j>=0;j--)r=mod(r*x+p[j]);return r}
 function colRank(cols,logAt=[]) {let piv=[],ids=[],pv=[],basis=[],dets=[],D=1,logs={};let nr=cols[0].length;
 for(let j=0;j<cols.length;j++){let a=Uint32Array.from(cols[j]);for(let t=0;t<piv.length;t++){let k=piv[t],z=a[k];if(z===0)continue;let b=basis[t];for(let i=0;i<nr;i++){if(b[i])a[i]=(a[i]-z*b[i]+P*P)%P}}
 let k=a.findIndex(v=>v!==0);if(k>=0){let raw=a[k],iv=inverse(raw);D=mod(D*raw);piv.push(k);ids.push(j);pv.push(raw);for(let i=0;i<nr;i++)a[i]=mod(a[i]*iv);basis.push(a)}
 if(logAt.includes(j+1))logs[j+1]={rank:piv.length,rows:piv.slice(),cols:ids.slice(),pivots:pv.slice(),det:D}
 }return {rank:piv.length,rows:piv,cols:ids,pivots:pv,det:D,logs};
 }
 function determinantFromColumns(cols,rows,ids){let A=rows.map(r=>ids.map(c=>cols[c][r])),D=1,n=A.length;
 for(let i=0;i<n;i++){let j=i;while(j<n&&A[j][i]===0)j++;if(j===n)return 0;if(j!==i){[A[i],A[j]]=[A[j],A[i]];D=mod(-D)}let z=A[i][i],iv=inverse(z);D=mod(D*z);for(let j=i+1;j<n;j++){let f=mod(A[j][i]*iv);if(f)for(let k=i;k<n;k++)A[j][k]=(A[j][k]-f*A[i][k]+P*P)%P}}
 return D}
 const ordered=R.purespan.rows.slice();let state=20261230;
 function rng(){state=(Math.imul(1664525,state)+1013904223)>>>0;return state}
 for(let j=ordered.length-1;j>=1;j--){let k=rng()%(j+1);[ordered[j],ordered[k]]=[ordered[k],ordered[j]]}
 assert(ordered.length===p&&S===13&&q===49&&new Set(ordered).size===p,"base parameters");
 const tangents=ordered.map(id=>{
 let polys=R.covers[id].map(rootPoly),evals=polys.map((f,i)=>R.nodes[i].map(x=>ev(f,x)));
 let out=[];for(let i=0;i<3;i++)for(let k=0;k<R.dims[i]-1;k++){
 out.push(R.tupleLabels.map(t=>{let v=pow(R.nodes[i][t[i]],k);for(let j=0;j<3;j++)if(j!==i)v=mod(v*evals[j][t[j]]);return v}));
 }return out;
 });
 // One deterministic actual last-vector matrix shared across D (use leading D coordinates), no retries.
 const Z=ordered.map(()=>Array.from({length:S},()=>1+(rng()%(P-1))));
 const ownerAudits=tangents.map((T,i)=>{let r=colRank(T);return {basisPosition:i,coverId:ordered[i],rank:r.rank,det:r.det,rows:r.rows,cols:r.cols}});
 assert(ownerAudits.every(x=>x.rank===S),"actual per-owner rank");
 const results=[];
 for(let D=1;D<=S;D++){
 let low=Math.floor(q*D/S),high=Math.ceil(q*D/S),cols=[];
 for(let j=0;j<high;j++)for(let a=0;a<S;a++) {
 let col=[];for(let r=0;r<q;r++)for(let k=0;k<D;k++)col.push(mod(tangents[j][a][r]*Z[j][k]));cols.push(col);
 }
 let logs=colRank(cols,[low*S,high*S]).logs;
 let signs=[["floor-active",low],["ceil-active",high]];
 for(let [sign,M] of signs){let Mlog=logs[M*S],expected=Math.min(q*D,M*S);assert(Mlog!==undefined,"missing snapshot");let det=determinantFromColumns(cols,Mlog.rows,Mlog.cols);assert(det===Mlog.det&&det!==0,"independent minor mismatch");results.push({D,sign,M,expected,rank:Mlog.rank,pass:Mlog.rank===expected,minor:Mlog})}
 }
 return {P,m,S,q,p,actualRootCoverBasis:ordered,lastVectorRows:Z,ownerAudits,results,passes:results.filter(x=>x.pass).length,failures:results.filter(x=>!x.pass).length};
}
