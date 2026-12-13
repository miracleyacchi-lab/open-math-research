import ResearchVerification.Friedland.SquareH2.CompactElimination1009

/-! Sparse row elimination. Every accepted pivot row is a genuine
linear combination of the original rows. We check its support and
nonzero leading coefficient, and use backward substitution on the
column labels in the trace, rather than a dense inverse or dense
triangular matrix. All arithmetic is exact. Staged source candidate.
-/
namespace ResearchVerification.Friedland.SquareH2.SparseReplay1009

open scoped BigOperators
abbrev F := ZMod 1009
abbrev Row (n : ℕ) := List (Fin n × ℤ)

def value {n : ℕ} (v : Fin n → F) : Row n → F
  | [] => 0
  | (j,a)::xs => (a:F)*v j+value v xs

def coeff {n : ℕ} (j : Fin n) : Row n → ℤ
  | [] => 0
  | (k,a)::xs => (if k=j then a else 0)+coeff j xs

theorem cast_mod (a : ℤ) : ((a%1009 : ℤ) : F)=(a:F) :=
  ZMod.intCast_mod a 1009

/-- Modulo reduction and pruning retain precisely the row equation. -/
def prune {n : ℕ} : Row n → Row n
  | [] => []
  | (j,a)::xs =>
    if a%1009=0 then prune xs else (j,a%1009)::prune xs

theorem value_prune {n : ℕ} (v : Fin n → F) (r : Row n) :
    value v (prune r)=value v r := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,a⟩ := x
    by_cases h : a%1009=0
    · have hz : (a:F)=0 := by
        rw [← cast_mod a,h,Int.cast_zero]
      simp [prune,h,value,ih,hz]
    · simp [prune,h,value,ih,cast_mod]

/-- Add a single term to the first matching index, or append a new
term. Duplicates are harmless: coeff sums every occurrence. -/
def addTerm {n : ℕ} (j : Fin n) (a : ℤ) : Row n → Row n
  | [] => [(j,a)]
  | (k,b)::xs =>
    if j=k then (k,b+a)::xs else (k,b)::addTerm j a xs

theorem value_addTerm {n : ℕ} (v : Fin n → F) (j : Fin n) (a : ℤ)
    (r : Row n) :
    value v (addTerm j a r)=value v r+(a:F)*v j := by
  induction r with
  | nil => simp [addTerm,value]
  | cons x xs ih =>
    obtain ⟨k,b⟩ := x
    by_cases h : j=k
    · subst k
      simp only [addTerm,if_pos rfl,value,Int.cast_add]
      ring
    · simp only [addTerm,if_neg h,value,ih]
      ring

def addScaledAux {n : ℕ} (c : ℤ) (r p : Row n) : Row n :=
  p.foldl (fun row t => addTerm t.1 (c*t.2) row) r

theorem value_addScaledAux {n : ℕ} (v : Fin n → F) (c : ℤ)
    (r p : Row n) :
    value v (addScaledAux c r p)=value v r+(c:F)*value v p := by
  induction p generalizing r with
  | nil => simp [addScaledAux,value]
  | cons x xs ih =>
    obtain ⟨j,a⟩ := x
    change value v (addScaledAux c (addTerm j (c*a) r) xs)=_
    rw [ih,value_addTerm]
    simp only [value,Int.cast_mul]
    ring

def addScaled {n : ℕ} (c : ℤ) (r p : Row n) : Row n :=
  prune (addScaledAux c r p)

theorem value_addScaled {n : ℕ} (v : Fin n → F) (c : ℤ)
    (r p : Row n) :
    value v (addScaled c r p)=value v r+(c:F)*value v p := by
  rw [addScaled,value_prune,value_addScaledAux]

theorem value_only {n : ℕ} (v : Fin n → F) (r : Row n) (j : Fin n)
    (h : ∀ t ∈ r,t.1≠j → v t.1=0) :
    value v r=(coeff j r:F)*v j := by
  induction r with
  | nil => simp [value,coeff]
  | cons x xs ih =>
    obtain ⟨k,a⟩ := x
    have htail : ∀ t ∈ xs,t.1≠j → v t.1=0 :=
      fun t ht hn => h t (List.mem_cons_of_mem _ ht) hn
    by_cases he : k=j
    · subst k
      simp only [value,coeff,if_pos rfl,Int.cast_add,ih htail]
      ring
    · have hz := h (k,a) (List.mem_cons_self) he
      simp [value,coeff,he,hz,ih htail]

structure Pivot (n : ℕ) where
  row : ℕ
  col : Fin n
  inv : ℤ

def clear {n : ℕ} (p : Pivot n) (pivot r : Row n) : Row n :=
  let q := coeff p.col r
  if q%1009=0 then r else addScaled (-q*p.inv) r pivot

theorem clear_sound {n : ℕ} (p : Pivot n) (pivot r : Row n)
    (v : Fin n → F) (hp : value v pivot=0) (hr : value v r=0) :
    value v (clear p pivot r)=0 := by
  unfold clear
  split
  · exact hr
  · rw [value_addScaled,hp,hr,mul_zero,add_zero]

def kills {n : ℕ} (rs : List (Row n)) (v : Fin n → F) : Prop :=
  ∀ r ∈ rs,value v r=0

def pick {A : Type} : List A → ℕ → Option A
  | [],_ => none
  | x::_,0 => some x
  | _::xs,i+1 => pick xs i

theorem pick_mem {A : Type} (rs : List A) (i : ℕ) (r : A)
    (h : pick rs i=some r) : r∈rs := by
  induction rs generalizing i with
  | nil => simp [pick] at h
  | cons x xs ih =>
    cases i with
    | zero => exact List.mem_cons.mpr (Or.inl (Option.some.inj h).symm)
    | succ i => exact List.mem_cons.mpr (Or.inr (ih i h))

/-- The support guard is deliberately checked instead of inferred
from a claimed Gaussian invariant. Even a malformed inverse
cannot make this checker prove a false kernel statement. -/
def allowed {n : ℕ} (p : Pivot n) (ps : List (Pivot n)) (r : Row n) : Bool :=
  r.all (fun t => decide (t.1=p.col ∨ t.1 ∈ ps.map Pivot.col))

def replay {n : ℕ} : List (Row n) → List (Pivot n) → Bool
  | _,[] => true
  | rs,p::ps =>
    match pick rs p.row with
    | none => false
    | some r => decide ((coeff p.col r : F)≠0) &&
      (allowed p ps r && replay (rs.map (clear p r)) ps)

theorem replay_sound {n : ℕ} (rs : List (Row n)) (tr : List (Pivot n))
    (h : replay rs tr=true) (v : Fin n → F) (hv : kills rs v) :
    ∀ j ∈ tr.map Pivot.col,v j=0 := by
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  induction tr generalizing rs with
  | nil => simp
  | cons p ps ih =>
    cases hr : pick rs p.row with
    | none => simp [replay,hr] at h
    | some r =>
      have H : (decide ((coeff p.col r : F)≠0) &&
          (allowed p ps r && replay (rs.map (clear p r)) ps))=true := by
        simpa only [replay,hr] using h
      obtain ⟨hn,ht⟩ := Bool.and_eq_true_iff.mp H
      obtain ⟨ha,ht⟩ := Bool.and_eq_true_iff.mp ht
      have hp := hv r (pick_mem rs p.row r hr)
      have hk : kills (rs.map (clear p r)) v := by
        intro s hs
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
        exact clear_sound p r q v hp (hv q hq)
      have hz := ih (rs.map (clear p r)) ht hk
      have hvp : v p.col=0 := by
        have hrow : ∀ t ∈ r,t.1≠p.col → v t.1=0 := by
          intro t ht hne
          have J := of_decide_eq_true (List.all_eq_true.mp ha t ht)
          exact hz t.1 (J.resolve_left hne)
        rw [value_only v r p.col hrow] at hp
        exact (mul_eq_zero.mp hp).resolve_left (of_decide_eq_true hn)
      intro j hj
      rcases List.mem_cons.mp hj with he|he
      · simpa only [he] using hvp
      · exact hz j he

def cover {n : ℕ} (tr : List (Pivot n)) : Bool :=
  (List.finRange n).all (fun j => decide (j ∈ tr.map Pivot.col))

def check {n : ℕ} (rs : List (Row n)) (tr : List (Pivot n)) : Bool :=
  cover tr && replay rs tr

theorem check_zero {n : ℕ} (rs : List (Row n)) (tr : List (Pivot n))
    (h : check rs tr=true) (v : Fin n → F) (hv : kills rs v) : v=0 := by
  obtain ⟨hc,hr⟩ := Bool.and_eq_true_iff.mp h
  funext j
  have hm := of_decide_eq_true (List.all_eq_true.mp hc j (List.mem_finRange j))
  exact replay_sound rs tr hr v hv j hm

/-- Literal row encoding and its exact evaluation, by finite recursion. -/
theorem value_ofFn {n : ℕ} (v : Fin n → F) (k : ℕ)
    (g : Fin k → Fin n × ℤ) :
    value v (List.ofFn g)=∑ i : Fin k,((g i).2:F)*v (g i).1 := by
  induction k with
  | zero => simp [value]
  | succ k ih =>
    rw [List.ofFn_succ]
    obtain ⟨j,a⟩ := g 0
    change value v (g 0 :: List.ofFn (fun i : Fin k => g i.succ))=_
    rw [Fin.sum_univ_succ]
    change ((g 0).2:F)*v (g 0).1+value v (List.ofFn (fun i : Fin k => g i.succ))=_
    rw [ih]

def ofMatrix {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) : List (Row n) :=
  List.ofFn (fun i => prune (List.ofFn (fun j => (j,A i j))))

theorem complex_unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (tr : List (Pivot n)) (h : check (ofMatrix A) tr=true) :
    IsUnit (A.map (Int.castRingHom ℂ)) := by
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  have hz (v : Fin n → F) (hv : (A.map (Int.castRingHom F)).mulVec v=0) : v=0 := by
    apply check_zero (ofMatrix A) tr h v
    intro row hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    rw [value_prune,value_ofFn]
    exact congrFun hv i
  have hu : IsUnit (A.map (Int.castRingHom F)) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective (A.map (Int.castRingHom F)).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    ext v
    simp only [LinearMap.mem_ker,Submodule.mem_bot,Matrix.mulVecLin_apply]
    exact ⟨hz v,fun h => by rw [h,Matrix.mulVec_zero]⟩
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

#print axioms replay_sound
#print axioms check_zero
#print axioms complex_unit
end ResearchVerification.Friedland.SquareH2.SparseReplay1009
