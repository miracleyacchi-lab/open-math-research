import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {join,dirname} from 'node:path';
function cert(src){
 const need=(ok,s)=>{if(!ok)throw Error(s)};
 const mod=x=>Number((x%101n+101n)%101n), m=x=>((x%101)+101)%101;
 const arr=key=>{const a=src.match(new RegExp("\\b"+key+"\\s*(?::[^\\n]*?)?\\s*:=\\s*#\\[([^\\]]*)\\]"));need(a,"missing "+key);return a[1].trim()?a[1].split(",").map(x=>BigInt(x.trim())):[]};
 const [h,t,j,e,f,p]=src.match(/Data (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) :=/).slice(1).map(Number);
 const [br,fr]=src.match(/StagesOK sel (\d+) (\d+) :=/).slice(1).map(Number);
 const b=h+2*j,c=b+e,r=t+3*j,n=3*b*c,w=3+b+c,own=r*w,orig=own+f+3*p;
 const [x,y,z,dy,dz,py,pz,dep,cols0,swaps0]=["x","y","z","dy","dz","py","pz","dep","cols","swaps"].map(arr);
 const cols=cols0.map(Number),swaps=swaps0.map(Number);
 need(cols.length===n&&swaps.length===n&&new Set(cols).size===n,"shape");
 need(x.length===3*r&&y.length===r*b&&z.length===r*c&&dy.length===r*b&&dz.length===r*c&&py.length===p*b&&pz.length===p*c&&dep.length===63*j,"literal dimensions");
 let supports=0,stages=0;
 for(let s=0;s<r;s++)for(const [len,F,D] of [[b,y,dy],[c,z,dz]])for(let k=0;k<len;k++){
  const allowed=s<t?(h===6?k<h:k===s):h<=k&&Math.floor((k-h)/2)===Math.floor((s-t)/3);
  need(allowed||F[s*len+k]===0n,"support");
  need(!(s<t||h<=k)||D[s*len+k]===0n,"perturbation support");
  need(h===6||s>=t||k!==s||F[s*len+k]===1n,"own coordinate");
  supports++;
 }
 for(let k=0;k<n;k++){
  const col=cols[k];need(col>=0&&col<orig+3*j,"column bound");
  const stage=col<own?0:col>=orig?1+Math.floor((col-orig)/3):col<own+f?j+1:j+2+Math.floor((col-own-f)/3);
  const expected=k<br?0:k<br+3*j?1+Math.floor((k-br)/3):k<br+3*j+fr?j+1:j+2+Math.floor((k-br-3*j-fr)/3);
  need(stage===expected,"stage "+k);stages++;
 }
 const local=(u,l)=>{const k=l%7,s=t+3*Math.floor(u/3)+Math.floor(l/7);return s*w+(k<3?k:k<5?3+h+2*Math.floor(u/3)+k-3:3+b+h+2*Math.floor(u/3)+k-5)};
 const entry=(row,col,deriv=false)=>{
  const i=Math.floor(row/(b*c)),k=Math.floor(row/c)%b,l=row%c;
  if(col<own){const s=Math.floor(col/w),a=col%w,X=x[s*3+i],Y=y[s*b+k],Z=z[s*c+l],Y1=dy[s*b+k],Z1=dz[s*c+l];return a<3?(a===i?(deriv?Y1*Z+Y*Z1:Y*Z):0n):a<3+b?(a-3===k?X*(deriv?Z1:Z):0n):(a-3-b===l?X*(deriv?Y1:Y):0n);}
  if(deriv)return 0n;
  if(col<own+f)return k<h&&l<h&&col-own===i*h*h+k*h+l?1n:0n;
  const s=Math.floor((col-own-f)/3),a=(col-own-f)%3;return a===i?py[s*b+k]*pz[s*c+l]:0n;
 };
 const short=(row,u,deriv)=>{let v=0n;for(let l=0;l<21;l++)v+=entry(row,local(u,l),deriv)*dep[u*21+l];return v};
 const A=Array.from({length:n},(_,i)=>cols.map(col=>mod(col<orig?entry(i,col):short(i,col-orig,true))));
 let deps=0;for(let i=0;i<n;i++)for(let u=0;u<3*j;u++){need(short(i,u,false)===0n,"dependency");deps++}
 let U=A.map(row=>row.slice()),L=Array.from({length:n},(_,i)=>Array.from({length:n},(_,k)=>+(i===k))),perm=Array.from({length:n},(_,i)=>i);
 const inv=Array.from({length:101},(_,x)=>{for(let y=1;y<101;y++)if(x*y%101===1)return y;return 0});
 for(let k=0;k<n;k++){
  const s=swaps[k];need(s>=k&&s<n,"pivot");
  [U[k],U[s]]=[U[s],U[k]];[perm[k],perm[s]]=[perm[s],perm[k]];
  for(let l=0;l<k;l++)[L[k][l],L[s][l]]=[L[s][l],L[k][l]];
  const a=inv[U[k][k]];need(a!==0,"zero pivot");
  for(let i=k+1;i<n;i++){const f=m(U[i][k]*a);L[i][k]=f;if(f)for(let l=k;l<n;l++)U[i][l]=m(U[i][l]-f*U[k][l])}
 }
 const B=10000n*BigInt(n)+2n;
 const pack=(row,b)=>row.reduceRight((v,d)=>b*v+BigInt(d),0n);
 const lower=L.map(row=>pack(row,101n)),upper=U.map(row=>pack(row,B));
 const powers=(b)=>{const a=[1n];for(let k=1;k<n;k++)a.push(a[k-1]*b);return a};
 const lowP=powers(101n),upP=powers(B);
 let checks=0,enc=0;
 for(let i=0;i<n;i++){
  need(L[i][i]===1&&U[i][i]!==0,"diagonal");
  let total=L[i].reduce((s,a,k)=>s+BigInt(a)*upper[k],0n);
  for(let j=0;j<n;j++){
   need(i>=j||L[i][j]===0,"lower");need(i<=j||U[i][j]===0,"upper");
   need(lower[i]/lowP[j]%101n===BigInt(L[i][j]),"lower decode");
   need(upper[i]/upP[j]%B===BigInt(U[i][j]),"upper decode");enc+=2;
   const dot=L[i].reduce((s,a,k)=>s+a*U[k][j],0);
   need(BigInt(dot)<B&&total%B===BigInt(dot)&&Number(total%B%101n)===A[perm[i]][j],"product");
   total/=B;checks++;
  }
  need(total===0n,"extra digit");
 }
 need(new Set(perm).size===n,"permutation");
 return {h,t,j,e,f,p,br,fr,n,perm,lower:lower.map(String),upper:upper.map(String),checks,enc,deps,supports,stages,diag:n};
}
function emit(id,src){
 const v=cert(src),{h,t,j,e,f,p,br,fr,n}=v;
 const chunk=n/3, name="Tile"+String(id).padStart(3,"0")+"Packed",ns="ResearchVerification.Friedland.SatelliteJetTemplates",dir="ResearchVerification/Friedland/SquareH2";
 const cut=src.indexOf("set_option maxRecDepth");
 if(!Number.isInteger(chunk)||cut<0)throw Error("source");
 const data=`import ResearchVerification.Friedland.SatelliteJetTemplates
import ResearchVerification.Friedland.SquareH2.PackedProduct

namespace ${ns}.Tile${id}

open ResearchVerification.Friedland.SquareH2.PackedProduct

${src.slice(0,cut).trimEnd().replaceAll("private def ","def ")}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem supports : Respects d := by
  unfold Respects markAllowed
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stages : StagesOK (h:=${h}) (t:=${t}) (j:=${j}) (e:=${e}) (f:=${f}) (p:=${p}) sel ${br} ${fr} := by
  unfold StagesOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem depZero : ∀ q u,shortProd (A d) d q u=0 := by
  have H : ∀ (i : Fin ${n}) (u : Fin ${3*j}),
      shortProd (A d) d ((rowCode ${h} ${j} ${e}).symm i) u=0 := by
    intro i
    fin_cases i <;> decide +kernel
  intro q u
  simpa only [Equiv.symm_apply_apply] using H (rowCode ${h} ${j} ${e} q) u

def permData : Array (Fin ${n}) := #[${v.perm.join(",")}]
def perm (i : Fin ${n}) : Fin ${n} := permData[i.val]?.getD i
def lowerData : Array ℕ := #[
  ${v.lower.join(",\n  ")}]
def upperData : Array ℕ := #[
  ${v.upper.join(",\n  ")}]
def uCode (i : Fin ${n}) : ℕ := upperData[i.val]?.getD 0
def lowerM : Matrix (Fin ${n}) (Fin ${n}) (ZMod 101) :=
  TriangularProductCertificate.lower lowerData
def upperM : Matrix (Fin ${n}) (Fin ${n}) (ZMod 101) :=
  fun i j => if i ≤ j then ((uCode i / base ${n} ^ j.val % base ${n} : ℕ) : ZMod 101) else 0

theorem upperTri : upperM.IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  simp [upperM,not_le_of_gt hij]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upperDiag : ∀ i,upperM i i ≠ 0 := by
  decide +kernel

def rowInBlock (b : Fin 3) (i : Fin ${chunk}) : Fin ${n} :=
  finProdFinEquiv (b,i)

end ${ns}.Tile${id}
`;
 const files=[{path:`${dir}/${name}Data.lean`,content:data}];
 for(let b=0;b<3;b++)files.push({path:`${dir}/${name}Block${b}.lean`,content:`import ResearchVerification.Friedland.SquareH2.${name}Data

namespace ${ns}.Tile${id}

open ResearchVerification.Friedland.SquareH2.PackedProduct

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code_block${b} (i : Fin ${chunk}) :
    uCode (rowInBlock ${b} i)=packNat (base ${n})
      (fun j => (upperM (rowInBlock ${b} i) j).val) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem product_block${b} (i : Fin ${chunk}) :
    rowCheck (((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id)
      lowerM uCode (rowInBlock ${b} i) := by
  unfold rowCheck
  fin_cases i <;> decide +kernel

#print axioms code_block${b}
#print axioms product_block${b}

end ${ns}.Tile${id}
`});
 const combine=(theoremName,statement,blockPrefix)=>`private theorem ${theoremName} (i : Fin ${n}) :
    ${statement} := by
  let e : Fin 3 × Fin ${chunk} ≃ Fin ${n} := finProdFinEquiv
  obtain ⟨⟨b,k⟩,hk⟩ := e.surjective i
  have hi : rowInBlock b k=i := hk
  rw [← hi]
  fin_cases b
  · exact ${blockPrefix}0 k
  · exact ${blockPrefix}1 k
  · exact ${blockPrefix}2 k

`;
 const main=`${Array.from({length:3},(_,i)=>`import ResearchVerification.Friedland.SquareH2.${name}Block${i}`).join("\n")}

namespace ${ns}.Tile${id}

open ResearchVerification.Friedland.SquareH2.PackedProduct

${combine("codeRow",`uCode i=packNat (base ${n}) (fun j => (upperM i j).val)`,"code_block")}${combine("productRow",`rowCheck (((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id)
      lowerM uCode i`,"product_block")}private theorem unitCheck : IsUnit ((minor d sel).map (Int.castRingHom ℂ)) :=
  ResearchVerification.Friedland.SquareH2.PackedProduct.complex_unit (minor d sel) perm lowerM upperM uCode
    codeRow productRow (TriangularProductCertificate.lower_tri lowerData)
    upperTri (TriangularProductCertificate.lower_diag lowerData) upperDiag

theorem verified : ∃ d : Data ${h} ${t} ${j} ${e} ${f} ${p}, ∃ sel : Fin ${n} → Aug ${h} ${t} ${j} ${e} ${f} ${p},
    Verified d sel ${br} ${fr} :=
  ⟨d,sel,checked_of_unit d sel ${br} ${fr} supports stages depZero unitCheck⟩

#print axioms verified

end ${ns}.Tile${id}
`;
 files.push({path:`${dir}/SatelliteJetData${name}.lean`,content:main});
 return {files,stats:{id,n,h,t,j,e,f,p,blocks:3,rowsPerBlock:chunk,productChecks:v.checks,encodingChecks:v.enc,dependencyChecks:v.deps,supportChecks:v.supports,stageChecks:v.stages,nonzeroDiagonal:v.diag,leanBytes:files.reduce((n,f)=>n+f.content.length,0)}};
}
const root=process.argv[2]||'.',out=process.argv[3],stats=[];
for(const p of ["Friedland/Research/2026-12-08/uniform-satellite-overmark/LeanTemplates/Templates0.lean","Friedland/Research/2026-12-08/uniform-satellite-overmark/LeanTemplates/Templates1.lean","Friedland/Research/2026-12-08/uniform-satellite-overmark/LeanTemplates/Templates2.lean"])for(const m of readFileSync(join(root,p),'utf8').matchAll(/namespace Tile(\d+)\n([\s\S]*?)\nend Tile\d+/g)){
 if(![6,7,14,21,22].includes(+m[1]))continue;const r=emit(+m[1],m[2]);stats.push(r.stats);if(out)for(const f of r.files){const q=join(out,f.path);mkdirSync(dirname(q),{recursive:true});writeFileSync(q,f.content);}
}
console.log(JSON.stringify(stats,null,2));
