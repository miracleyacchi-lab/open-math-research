import json
from pathlib import Path
R=json.loads(Path('Embeddings.json').read_text())
def ls(x):return '['+','.join(map(str,x))+']'
src='''import SplitR2Reindex172

namespace RectangularH3.SmallWide.Split169

structure R2EmbeddingData where
  m : ℕ
  s : ℕ
  base : ℕ
  succBase : ℕ
  cutoff : ℕ
  units : List ℕ
  survivors : List ℕ
  outside : List ℕ
  reserved : List ℕ
  deriving Inhabited

def r2EmbeddingData : Fin 12 → R2EmbeddingData
'''
for i,x in enumerate(R):
 nums=[str(x[k]) for k in ('m','S','base','sb','w')]+[ls(x[k]) for k in ('U','V','O','I')]
 src+=f"  | {i} => ⟨"+','.join(nums)+"⟩\n"
src+='  | _ => default\n\n'
src+='''
/-- Ledger constraints checked once per actual seat, not pairwise across the large label set. -/
structure R2EmbeddingOK (X : R2EmbeddingData) : Prop where
  m_eq : (66-X.s)+13=X.m
  width : 66-X.s ≤ 39
  cutoff_lo : 13 ≤ X.cutoff
  cutoff_hi : X.cutoff ≤ X.m
  bank_sum : (X.units.length+X.survivors.length)+(X.outside.length+X.reserved.length)=27
  phys_bounds : X.base+X.m ≤ 593 ∧ X.succBase+X.s ≤ 593
  intervals :
    (X.base+X.m ≤ X.succBase ∨ X.succBase+X.s ≤ X.base) ∧
    (X.base+X.m ≤ 79 ∨ 118 ≤ X.base) ∧
    (X.succBase+X.s ≤ 79 ∨ 118 ≤ X.succBase)
  units_nd : X.units.Nodup
  survives_nd : X.survivors.Nodup
  outside_nd : X.outside.Nodup
  reserved_nd : X.reserved.Nodup
  units_ok : X.units.all (fun j => (X.cutoff≤j) && (j<X.m))=true
  survives_ok : X.survivors.all (fun j => j<13)=true
  outside_ok : X.outside.all (fun j => (j<593) &&
    ((j<X.base)||(X.base+X.m≤j)) &&
    ((j<X.succBase)||(X.succBase+X.s≤j)) &&
    ((j<79)||(118≤j)))=true
  reserved_ok : X.reserved.all (fun j => j<X.s)=true

set_option maxHeartbeats 3000000 in
theorem r2_embedding_ok (j : Fin 12) : R2EmbeddingOK (r2EmbeddingData j) := by
  fin_cases j <;> constructor <;> decide +kernel

private theorem get_mem_exact (L : List ℕ) (j : Fin L.length) : L[j.val] ∈ L :=
  List.getElem_mem j.isLt

def embedList (L : List ℕ) (n : ℕ) (hnd : L.Nodup)
    (h : ∀ j ∈ L, j<n) : Fin L.length ↪ Fin n where
  toFun j := ⟨L[j.val],h _ (get_mem_exact L j)⟩
  inj' := fun i j he => Fin.ext ((List.getElem_inj hnd).mp (congrArg Fin.val he))

theorem get_units_bounds (X : R2EmbeddingData) (h : R2EmbeddingOK X)
    (j : ℕ) (hj : j∈X.units) : X.cutoff≤j ∧ j<X.m := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.units_ok j hj

theorem get_outside_bounds (X : R2EmbeddingData) (h : R2EmbeddingOK X)
    (j : ℕ) (hj : j∈X.outside) :
    ((j<593 ∧ (j<X.base ∨ X.base+X.m≤j)) ∧
      (j<X.succBase ∨ X.succBase+X.s≤j)) ∧
      (j<79 ∨ 118≤j) := by
  simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h.outside_ok j hj

def r2UnitsEmb (X : R2EmbeddingData) (h : R2EmbeddingOK X) : Fin X.units.length ↪ Fin X.m :=
  embedList X.units X.m h.units_nd fun j hj => (get_units_bounds X h j hj).2

theorem r2_units_cutoff (X : R2EmbeddingData) (h : R2EmbeddingOK X) (j : Fin X.units.length) :
    X.cutoff≤(r2UnitsEmb X h j).val :=
  (get_units_bounds X h _ (get_mem_exact X.units j)).1

def r2SurvivesEmb (X : R2EmbeddingData) (h : R2EmbeddingOK X) :
    Fin X.survivors.length ↪ Fin 13 :=
  embedList X.survivors 13 h.survives_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.survives_ok j hj

def r2ReservedEmb (X : R2EmbeddingData) (h : R2EmbeddingOK X) :
    Fin X.reserved.length ↪ Fin X.s :=
  embedList X.reserved X.s h.reserved_nd fun j hj => by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h.reserved_ok j hj

def r2OutsideEmb (X : R2EmbeddingData) (h : R2EmbeddingOK X) :
    Fin X.outside.length ↪ Fin 593 :=
  embedList X.outside 593 h.outside_nd fun j hj => (get_outside_bounds X h j hj).1.1.1

#print axioms r2_embedding_ok
#print axioms r2UnitsEmb
end RectangularH3.SmallWide.Split169
'''
Path('SplitR2EmbedData172.lean').write_text(src)
