// Independent physical column reconstruction; selected original row/column minor transposed.
// Run replay(w) on parsed each literal JSON; compare rank and determinant.
function replay(w){
const p=w.prime,dims=w.dims,N=dims.reduce((a,b)=>a*b,1),D=1+dims.reduce((a,b)=>a+b-1,0),C=w.full*D+(w.alpha||0)*(w.n||0),rows=w.selectedPhysicalRows,cols=w.selectedOriginalColsInPivotOrder,n=rows.length;
if(N!==w.ambient||C!==w.affineColumns||n!==Math.min(N,C)||new Set(rows).size!==n||new Set(cols).size!==n||rows.some(i=>i<0||i>=N)||cols.some(i=>i<0||i>=C))throw Error("shape");
const inv=new Uint32Array(p);for(let a=1;a<p;a++){let x=a,y=1,e=p-2;while(e){if(e&1)y=y*x%p;x=x*x%p;e>>=1}inv[a]=y;}
const rc=rows.map(x=>{let a=[];for(let j=dims.length-1;j>=0;j--){a[j]=x%dims[j];x=Math.floor(x/dims[j]);}return a;});
const desc=[];for(const pt of w.actualFullPoints){if(pt.length!==dims.length||pt.some((v,j)=>v.length!==dims[j]||v[0]!==1||v.some(x=>!Number.isInteger(x)||x<0||x>=p)))throw Error("pt");desc.push([pt,-1,-1]);for(let j=0;j<dims.length;j++)for(let t=1;t<dims[j];t++)desc.push([pt,j,t]);}
for(const f of w.actualAFiberLabels){const j=w.W.length;if(f.length!==j+1||f.some((v,k)=>v[0]!==1||v.length!==(k===j?dims[j+1]:dims[k])))throw Error("fiber");for(let t=0;t<w.n;t++)desc.push([[...f.slice(0,j),null,f[j]],j,t]);}
if(desc.length!==C)throw Error("cols");const A=cols.map(id=>{let [v,k,t]=desc[id];let a=new Uint32Array(n);for(let i=0;i<n;i++){const c=rc[i];if(k>=0&&c[k]!==t)continue;let x=1;for(let j=0;j<dims.length;j++)if(j!==k)x=x*v[j][c[j]]%p;a[i]=x;}return a;});
let det=1,sw=0;for(let i=0;i<n;i++){let j=i;while(j<n&&!A[j][i])j++;if(j===n)throw Error("singular at "+i);if(i!==j){[A[i],A[j]]=[A[j],A[i]];det=p-det;sw++;}const v=A[i][i],iv=inv[v];det=det*v%p;const ai=A[i];for(let j=i+1;j<n;j++){const aj=A[j],c=aj[i]*iv%p;if(!c)continue;aj[i]=0;for(let k=i+1;k<n;k++)aj[k]=(aj[k]+p*p-c*ai[k])%p;}}
if(det!==w.pivotProductDeterminant)throw Error("det");return {id:w.id,N,C,rank:n,det,transposeSwaps:sw};}
