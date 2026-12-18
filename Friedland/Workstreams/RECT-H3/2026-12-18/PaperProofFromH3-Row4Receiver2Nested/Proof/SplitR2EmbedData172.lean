import SplitR2Reindex172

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
  | 0 => ⟨39,40,0,39,26,[26],[0,1,2,3,4,5,6,7,8,9,10,11,12],[269,270,271,272,273,274,275,276,277,278,279,280,281],[]⟩
  | 1 => ⟨39,40,0,39,26,[26,27],[1,2,3,4,5,6,7,8,9,10,11,12],[282,283,284,285,286,287,288,289,290,291,292,293,294],[]⟩
  | 2 => ⟨39,40,0,39,26,[26,27,28],[2,3,4,5,6,7,8,9,10,11,12],[295,296,297,298,299,300,301,302,303,304,305,306,307],[]⟩
  | 3 => ⟨39,40,0,39,26,[26,27,28,29],[3,4,5,6,7,8,9,10,11,12],[308,309,310,311,312,313,314,315,316,317,318,319,320],[]⟩
  | 4 => ⟨39,40,0,39,26,[26,27,28,29,30],[4,5,6,7,8,9,10,11,12],[321,322,323,324,325,326,327,328,329,330,331,332,333],[]⟩
  | 5 => ⟨39,40,0,39,26,[26,27,28,29,30,31],[5,6,7,8,9,10,11,12],[334,335,336,337,338,339,340,341,342,343,344,345,346],[]⟩
  | 6 => ⟨40,39,553,0,14,[20],[6,7,8,9,10,11,12],[353,354,355,356,357,358],[13,0,1,2,3,4,5,6,7,8,9,10,11]⟩
  | 7 => ⟨40,39,553,0,14,[20,21],[7,8,9,10,11,12],[359,360,361,362,363,364],[14,0,1,2,3,4,5,6,7,8,9,10,11]⟩
  | 8 => ⟨40,39,553,0,14,[20,21,22],[8,9,10,11,12],[365,366,367,368,369,370],[15,0,1,2,3,4,5,6,7,8,9,10,11]⟩
  | 9 => ⟨40,39,553,0,14,[20,21,22,24],[10,11,12],[371,372,373,374,375,376,377],[16,0,1,2,3,4,5,6,7,8,9,10,11]⟩
  | 10 => ⟨40,39,553,0,14,[20,21,22,24,25],[11,12],[378,379,380,381,382,383,384],[17,0,1,2,3,4,5,6,7,8,9,10,11]⟩
  | 11 => ⟨39,40,0,39,26,[26,27,28,29,30,31,37],[11,12],[486,487,488,489,490,491,492,493,494,495,565,559,560,561,562,563,564,566],[]⟩
  | _ => default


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
