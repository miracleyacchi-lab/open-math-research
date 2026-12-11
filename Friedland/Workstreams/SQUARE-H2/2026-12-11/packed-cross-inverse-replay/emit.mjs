// Retained cross factors only. Generate transient Lean modules; never commit generated matrices.
import { readFileSync, writeFileSync, existsSync } from 'node:fs';
import { join } from 'node:path';
import { createHash } from 'node:crypto';
function generate(source) {
  const P=1009,N=36,B=1008*1008*N+2;
  function check(b,msg){if(!b)throw Error(msg);}
  function mod(x){return ((x%P)+P)%P;}
  function pow(x,n){let r=1;while(n){if(n%2)r=mod(r*x);x=mod(x*x);n=Math.floor(n/2);}return r;}
  function pack(v,base){return v.reduceRight((a,x)=>a*BigInt(base)+BigInt(x),0n);}
  function matrix(f){return Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>f(i,j)));}
  const parse=(key)=>source.match(new RegExp(key+"\\s*:=\\s*#\\[([\\d,\\s]+)\\]"))[1].match(/\d+/g).map(Number);
  const pure=parse("pure"), marks=parse("marks");
  check(pure.length===756&&marks.length===102&&[...pure,...marks].every(x=>x>=0&&x<P),"factor shape");
  const pref="ResearchVerification.Friedland.SquareH2.";
  const files={};let products=0,packedEntries=0,checks=0;
  const arr=v=>"#[\n  "+v.map(String).join(",\n  ")+"\n]";
  const factor=(b,t,u)=>pure[(b*9+t)*21+u];
  const id=(i,j)=>+(i===j);
  const pairs=[];
  for(let b=0;b<4;b++)for(let c=0;c<4;c++)if(b!==c){
    pairs.push([b,c]);
    // xrCode: (i,j,k) -> 4*i+2*j+k; xeCode: (t,arm) -> 4*t+arm.
    const A=matrix((row,col)=>{
      const t=Math.floor(row/4),arm=row%4,i=Math.floor(col/4),j=Math.floor(col/2)%2,k=col%2;
      return arm<2 ? (arm===k?mod(factor(b,t,i)*factor(b,t,9+j)):0)
                   : (arm-2===j?mod(factor(c,t,i)*factor(c,t,15+k)):0);
    });
    const E=A.map((r,i)=>r.concat(Array.from({length:N},(_,j)=>id(i,j))));
    for(let j=0;j<N;j++){
      const i=E.findIndex((r,i)=>i>=j&&r[j]!==0);
      check(i>=j,`singular ${b},${c},${j}`);
      [E[i],E[j]]=[E[j],E[i]];
      const inv=pow(E[j][j],P-2);check(mod(E[j][j]*inv)===1,"inverse");
      E[j]=E[j].map(x=>mod(x*inv));
      for(let i=0;i<N;i++)if(i!==j&&E[i][j]){
        const z=E[i][j];E[i]=E[i].map((x,k)=>mod(x-z*E[j][k]));
      }
    }
    const V=E.map((r,i)=>{check(r.slice(0,N).every((v,j)=>v===id(i,j)),"Gauss Jordan");return r.slice(N);});
    const codes=A.map(r=>pack(r,B));
    for(const [L,U] of [[V,A],[A,V]]){
      for(let i=0;i<N;i++)for(let j=0;j<N;j++){
        check(mod(L[i].reduce((s,x,k)=>s+x*U[k][j],0))===id(i,j),"direct product");
        products++;
      }
    }
    for(let i=0;i<N;i++){
      let s=V[i].reduce((a,x,k)=>a+BigInt(x)*codes[k],0n);
      for(let j=0;j<N;j++){
        check(Number(s%BigInt(B))%P===id(i,j),"packed product");
        s/=BigInt(B);packedEntries++;
      }
      check(s===0n,"no carry");
    }
    const name=`OddHeadCore912PackedCross${b}${c}`, ns=pref+name;
    files[name+".lean"]=`import ${pref}OddHeadCore912FixedData
import ${pref}PackedRectangular1009

namespace ${ns}
open Matrix HeadCoreFactorPort PackedRectangular1009
open OddHeadCore912Fixed (D)

private def A0 : Matrix (Fin 36) (Fin 36) ℤ :=
  crossMatrix (a:=9) (h:=4) (k:=6) D (${b} : Fin 4) (${c} : Fin 4)
private def A : Matrix (Fin 36) (Fin 36) (ZMod 1009) :=
  HeadCoreFiniteKernel.modM A0
private def Vrows : Array ℕ := ${arr(V.map(r=>pack(r,P)))}
private def V : Matrix (Fin 36) (Fin 36) (ZMod 1009) := packedMatrix Vrows
private def codes : Array ℕ := ${arr(codes)}
private def code (k : Fin 36) : ℕ := codes[k.val]?.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem codeOK (k : Fin 36) :
    code k = PackedProduct.packNat (base 36) (fun j => (A k j).val) := by
  fin_cases k <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowsOK (i : Fin 36) :
    rowCheck (1 : Matrix (Fin 36) (Fin 36) (ZMod 1009)) V code i := by
  unfold rowCheck
  fin_cases i <;> decide +kernel

theorem product : V * A = 1 := by
  ext i j
  exact (row_sound (1 : Matrix (Fin 36) (Fin 36) (ZMod 1009)) V A code codeOK i (rowsOK i) j).symm

theorem kernel (v : Fin 36 → ℂ) (hv : (A0.map (Int.castRingHom ℂ)).mulVec v=0) :
    v=0 := by
  apply HeadCoreJointLift.complex_kernel A0 _ v hv
  intro w hw
  change A.mulVec w=0 at hw
  have h := congrArg V.mulVec hw
  rw [Matrix.mulVec_mulVec,product,Matrix.one_mulVec,Matrix.mulVec_zero] at h
  exact h

#print axioms product
#print axioms kernel
end ${ns}
`;
    checks++;
  }
  const name="OddHeadCore912PackedCrosses",ns=pref+name;
  const imports=pairs.map(([b,c])=>"import "+pref+`OddHeadCore912PackedCross${b}${c}`).join("\n");
  let branches="";
  for(let b=0;b<4;b++)for(let c=0;c<4;c++)branches+=b===c?"  · exact (hbc rfl).elim\n":`  · exact OddHeadCore912PackedCross${b}${c}.kernel v hv\n`;
  files[name+".lean"]=`${imports}

namespace ${ns}
open Matrix HeadCoreFactorPort
open OddHeadCore912Fixed (D)

theorem cross_kernel (b c : Fin 4) (hbc : b≠c) (v : Fin (nx 9) → ℂ)
    (hv : ((crossMatrix (a:=9) (h:=4) (k:=6) D b c).map (Int.castRingHom ℂ)).mulVec v=0) :
    v=0 := by
  fin_cases b <;> fin_cases c
${branches}
#print axioms cross_kernel
end ${ns}
`;
  return {files, stats:{checks,products,packedEntries,modules:Object.keys(files).length,generatedBytes:Object.values(files).reduce((a,s)=>a+s.length,0)}};
}
const [source,dst]=process.argv.slice(2);
if(!source||!dst)throw Error('usage: node emit.mjs retained-source.lean transient-dir');
const raw=readFileSync(source);
const blob=createHash('sha1').update('blob '+raw.length+'\0').update(raw).digest('hex');
if(blob!=='bab0846eb695b566f2735faa21fc333cad337241')throw Error('unexpected original blob '+blob);
const {files,stats}=generate(raw.toString('utf8'));
for(const [name,content] of Object.entries(files)){
  const path=join(dst,name);if(existsSync(path))throw Error('refuse to overwrite '+path);
  writeFileSync(path,content,{flag:'wx'});
}
console.log(JSON.stringify(stats));
