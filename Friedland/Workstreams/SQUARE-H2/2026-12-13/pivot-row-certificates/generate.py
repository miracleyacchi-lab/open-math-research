#!/usr/bin/env python3
"""Emit only chosen pivot rows and their earlier-row uses.
Every row is checked independently against the original literal matrix.
"""
import importlib.util,json,sys,subprocess
from pathlib import Path
here=Path(__file__).resolve().parent
root=here.parent
dest=Path("ResearchVerification/Friedland/SquareH2")
pfx="ResearchVerification.Friedland.SquareH2."
stem="SimplifiedSubmission"
ns=pfx+"PivotRowPilot"
spec=importlib.util.spec_from_file_location("producer",root/"chunked-sparse-replay"/"generate.py")
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
i=int(sys.argv[1])
assert 0<=i<12
subprocess.run([sys.executable,str(root/"minimal-jet-arithmetic"/"stage.py"),str(i)],check=True)
x=json.loads((root/"restricted-direct-jet"/"audit.json").read_text())["profiles"][i]
trace=json.loads((root/"sparse-jet-replay"/"audit.json").read_text())["profiles"][i]["trace"]
R=g.matrix(x);n=x["N"];W=[];remaining={j for _,j,_ in trace};ops=0
for r,j,u in trace:
    row=R[r].copy();uses=[]
    for l,(p,c,z,s,_) in enumerate(W):
        q=row.get(c,0)
        if not q:continue
        uses.append(l)
        for k,v in s.items():
            z0=(row.get(k,0)-q*z*v)%1009
            if z0:row[k]=z0
            else:row.pop(k,None)
            ops+=1
    assert j in remaining and row.get(j,0)*u%1009==1 and set(row)<=remaining
    W.append((r,j,u,row,uses));remaining.remove(j)
assert len(W)==n and not remaining
def imp(name):return "import "+pfx+stem+name+"\n"
def write(name,text):
    p=dest/(stem+name+".lean");p.write_text(text)
    print("ROW_SOURCE",name,len(text.encode()),flush=True)
write("SparseReplayChunks",(root/"chunked-sparse-replay"/"SparseReplayChunks.lean").read_text())
write("PivotRowCertificates",(here/"PivotRowCertificates.lean").read_text())
head=f"""namespace {ns}
open SparseReplay1009 SparseReplayChunks PivotRowCertificates RestrictedDirectJet SparseJetUnits
"""
end=f"\nend {ns}\n"
source=imp("PivotRowCertificates")+imp("JetTraceData")+head+f"def A := directMinor data{i} sel{i}\n"
source+=f"def ws : List (Witness {n}) := [\n"
for r,j,u,row,uses in W:
    encoded=g.encode(row,n)
    count,code=encoded[1:-1].split(",")
    source+=f"  ⟨⟨{r},{j},{u}⟩,decodeRow {n} (by decide) {count} {code},[{','.join(map(str,uses))}]⟩,\n"
source+="]\n"
source+=f"theorem ws_len : ws.length={n} := by decide +kernel\n"
write("PivotRowData",source+end)
blocks=(n+7)//8;mods=[]
for b in range(blocks):
    name=f"PivotRowBlock{b}"
    write(name,imp("PivotRowData")+head+f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block{b} : blockOK (origin A) ws {b}=true := by
  decide +kernel
"""+end)
    mods.append(pfx+stem+name)
s="".join("import "+m+"\n" for m in mods)+head
s+="set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
s+=f"""theorem blocks : ∀ b : Fin {blocks}, blockOK (origin A) ws b.val=true := by
  intro b
  have hb := b.isLt
  have H : {' ∨ '.join('b.val='+str(b) for b in range(blocks))} := by omega
  rcases H with {'|'.join('h' for _ in range(blocks))}
"""
for b in range(blocks):s+=f"  · rw [h]; exact block{b}\n"
s+=f"""theorem rows : ∀ j < ws.length,checkAt (origin A) ws j=true := by
  apply rows_of_blocks
  intro b hb
  rw [ws_len] at hb
  exact blocks ⟨b,hb⟩
theorem support : triangular ws=true := by decide +kernel
theorem covers : cover (ws.map Witness.p)=true := by decide +kernel
theorem exact_kernel (v : Fin {n} → F)
    (hv : (A.map (Int.castRingHom F)).mulVec v=0) : v=0 :=
  kernel_zero A ws rows support covers v hv
#print axioms exact_kernel
"""+end
write("PivotRowCheck",s)
# Use the checked original modular-kernel-to-complex implication
# (same proof as the tail of the existing sparse complex_unit).
source=imp("PivotRowCheck")+imp("SparseReplay1009")+imp("RestrictedDirectJet")+head
source+=f"""open Matrix
theorem unit : IsUnit (A.map (Int.castRingHom ℂ)) := by
  let : Fact (Nat.Prime 1009) := ⟨SparseReplay1009.prime1009⟩
  have hu : IsUnit (A.map (Int.castRingHom F)) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective (A.map (Int.castRingHom F)).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    ext v
    simp only [LinearMap.mem_ker,Submodule.mem_bot,Matrix.mulVecLin_apply]
    exact ⟨exact_kernel v,fun h => by rw [h,Matrix.mulVec_zero]⟩
  have hdet : (A.map (Int.castRingHom F)).det≠0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hA : A.det≠0 := by
    intro he
    apply hdet
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,he,map_zero]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
  change (A.det:ℂ)≠0
  exact_mod_cast hA
#print axioms unit
"""+end
write("PivotRowUnit",source)
(here/"staged-blocks.txt").write_text("\n".join(mods)+"\n")
print("PIVOT_ROW_PRODUCER_OK",i,n,"blocks",blocks,"updates",ops,flush=True)
