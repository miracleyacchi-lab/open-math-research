import Mathlib

/-! The normalized modular Gaussian elimination used by the
adapted-factor local and streaming window certificates.

A successful replay preserves the actual kernel in BOTH directions.
Each inverse is checked modulo 1009 before use. The computation
uses whole-row transformations; no assumptions about omitted prefix
entries are needed for the soundness theorem. Source candidate.
-/
namespace ResearchVerification.Friedland.SquareH2.NormalizedReplay

open scoped BigOperators
abbrev F := ZMod 1009
abbrev Table (r c : ℕ) := Vector (Vector ℤ c) r

theorem prime1009 : Nat.Prime 1009 := by decide +kernel

structure Pivot (r c : ℕ) where
  row : Fin r
  swap : Fin r
  col : Fin c
  inv : ℤ
  full : Bool

def entry {r c : ℕ} (A : Table r c) (i : Fin r) (j : Fin c) : ℤ :=
  A[i.val][j.val]

def ofMatrix {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) : Table r c :=
  Vector.ofFn (fun i => Vector.ofFn (A i))

def asMod {r c : ℕ} (A : Table r c) : Matrix (Fin r) (Fin c) F :=
  fun i j => entry A i j

def index {r c : ℕ} (p : Pivot r c) (i : Fin r) : Fin r :=
  Equiv.swap p.row p.swap i

def selected {r c : ℕ} (p : Pivot r c) (i : Fin r) : Prop :=
  p.full = true ∨ p.row < i

instance {r c : ℕ} (p : Pivot r c) (i : Fin r) : Decidable (selected p i) := by
  unfold selected
  infer_instance

def step {r c : ℕ} (A : Table r c) (p : Pivot r c) : Table r c :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    if i=p.row then (p.inv*entry A (index p i) j)%1009
    else if selected p i then
      (entry A (index p i) j -
        entry A (index p i) p.col*p.inv*entry A (index p p.row) j)%1009
    else entry A (index p i) j

theorem step_entry {r c : ℕ} (A : Table r c) (p : Pivot r c)
    (i : Fin r) (j : Fin c) :
    entry (step A p) i j =
      if i=p.row then (p.inv*entry A (index p i) j)%1009
      else if selected p i then
        (entry A (index p i) j -
          entry A (index p i) p.col*p.inv*entry A (index p p.row) j)%1009
      else entry A (index p i) j := by
  simp [step,entry]

def rowEval {r c : ℕ} (A : Table r c) (v : Fin c → F) (i : Fin r) : F :=
  ∑ j : Fin c,(entry A i j : F)*v j

def Kills {r c : ℕ} (A : Table r c) (v : Fin c → F) : Prop :=
  ∀ i,rowEval A v i=0

theorem kills_iff {r c : ℕ} (A : Table r c) (v : Fin c → F) :
    Kills A v ↔ (asMod A).mulVec v=0 := by
  constructor
  · intro h
    funext i
    exact h i
  · intro h i
    exact congrFun h i

theorem step_eval {r c : ℕ} (A : Table r c) (p : Pivot r c)
    (v : Fin c → F) (i : Fin r) :
    rowEval (step A p) v i =
      if i=p.row then (p.inv : F)*rowEval A v (index p i)
      else if selected p i then rowEval A v (index p i) -
        (entry A (index p i) p.col : F)*(p.inv : F)*rowEval A v (index p p.row)
      else rowEval A v (index p i) := by
  have hcast (z : ℤ) : ((z % 1009 : ℤ) : F) = (z : F) :=
    ZMod.intCast_mod z 1009
  by_cases hi : i=p.row
  · simp only [rowEval,step_entry,if_pos hi,hcast,Int.cast_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · by_cases hs : selected p i
    · simp only [rowEval,step_entry,if_neg hi,if_pos hs,hcast,
        Int.cast_sub,Int.cast_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · simp only [rowEval,step_entry,if_neg hi,if_neg hs]

/-- Every output equation is necessary, even with a malformed
pivot or an incorrect proposed inverse. -/
theorem step_sound {r c : ℕ} (A : Table r c) (p : Pivot r c)
    (v : Fin c → F) (h : Kills A v) : Kills (step A p) v := by
  intro i
  rw [step_eval]
  by_cases hi : i=p.row
  · rw [if_pos hi,h (index p i),mul_zero]
  · rw [if_neg hi]
    by_cases hs : selected p i
    · rw [if_pos hs,h (index p i),h (index p p.row),mul_zero,sub_zero]
    · rw [if_neg hs]
      exact h (index p i)

/-- If the scaling coefficient is nonzero, the row transformation
also preserves the converse. This is enough for reconstructing
kernel bases and augmented inverse matrices. -/
theorem step_equiv {r c : ℕ} (A : Table r c) (p : Pivot r c)
    (v : Fin c → F) (hn : (p.inv : F)≠0) :
    Kills (step A p) v ↔ Kills A v := by
  let : Fact (Nat.Prime 1009) := ⟨prime1009⟩
  constructor
  · intro h
    have hp := h p.row
    rw [step_eval,if_pos rfl] at hp
    have hp0 : rowEval A v (index p p.row)=0 :=
      (mul_eq_zero.mp hp).resolve_left hn
    have hall (i : Fin r) : rowEval A v (index p i)=0 := by
      by_cases hi : i=p.row
      · rwa [hi]
      · have H := h i
        rw [step_eval,if_neg hi] at H
        by_cases hs : selected p i
        · simpa only [if_pos hs,hp0,mul_zero,sub_zero] using H
        · simpa only [if_neg hs] using H
    intro j
    obtain ⟨i,hi⟩ := (Equiv.swap p.row p.swap).surjective j
    rw [← hi]
    exact hall i
  · exact step_sound A p v

def pivotOK {r c : ℕ} (A : Table r c) (p : Pivot r c) : Bool :=
  decide ((entry A (index p p.row) p.col*p.inv)%1009=1)

theorem inverse_nonzero {r c : ℕ} (A : Table r c) (p : Pivot r c)
    (h : pivotOK A p=true) : (p.inv : F)≠0 := by
  have H : (entry A (index p p.row) p.col*p.inv)%1009=1 :=
    of_decide_eq_true h
  have hcast (z : ℤ) : ((z % 1009 : ℤ) : F) = (z : F) :=
    ZMod.intCast_mod z 1009
  have H' : (entry A (index p p.row) p.col : F)*(p.inv : F)=1 := by
    rw [← Int.cast_mul,← hcast (entry A (index p p.row) p.col*p.inv),H,Int.cast_one]
  intro hz
  rw [hz,mul_zero] at H'
  exact (show (0 : F) ≠ 1 by decide) H'

/-- An untrusted row trace is accepted only when every proposed
inverse is correct. A malformed trace cannot produce a theorem. -/
def run {r c : ℕ} : Table r c → List (Pivot r c) → Option (Table r c)
  | A,[] => some A
  | A,p::ps => if pivotOK A p then run (step A p) ps else none

theorem run_equiv {r c : ℕ} (A B : Table r c) (tr : List (Pivot r c))
    (h : run A tr=some B) (v : Fin c → F) :
    Kills B v ↔ Kills A v := by
  induction tr generalizing A with
  | nil =>
    have he : A=B := Option.some.inj h
    subst B
    rfl
  | cons p ps ih =>
    by_cases hp : pivotOK A p=true
    · have hs : run (step A p) ps=some B := by
        simpa only [run,if_pos hp] using h
      exact (ih (step A p) hs).trans
        (step_equiv A p v (inverse_nonzero A p hp))
    · simp [run,hp] at h

/-- Necessary parametrization from actual unit pivot columns.
No independent assertion about the remaining residual row rank is
required. Free variables retain their original column labels. -/
theorem solve_pivot_rows {r c : ℕ} {P U : Type} [Fintype P] [Fintype U]
    [DecidableEq P] (A : Table r c) (e : P ⊕ U ≃ Fin c)
    (row : P → Fin r)
    (hunit : ∀ i j : P,(entry A (row i) (e (.inl j)) : F)=
      if i=j then 1 else 0)
    (v : Fin c → F) (hv : Kills A v) (i : P) :
    v (e (.inl i)) =
      -(∑ j : U,(entry A (row i) (e (.inr j)) : F)*v (e (.inr j))) := by
  have H := hv (row i)
  unfold rowEval at H
  rw [← e.sum_comp (fun j => (entry A (row i) j : F)*v j),
    Fintype.sum_sum_type] at H
  simp_rw [hunit] at H
  have H' : (∑ j : P,(if i=j then (1:F) else 0)*v (e (.inl j))) =
      v (e (.inl i)) := by
    simp [ite_mul]
  rw [H'] at H
  exact eq_neg_of_add_eq_zero_left H

section ActualCoreSample

/-! The first marked slice of (9,217,217), h=5,k=7.
The source uses the original LCG, not an arbitrary reduced matrix.
17 literal mark equations on 25 core entries; 15 pivots. -/
def lcgNext (s : ℕ) : ℕ := (1664525*s+1013904223)%4294967296
def draw : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,s =>
    let t := lcgNext s
    (t/256)%1009 :: draw n t

def sampleFactors : Array ℕ := (draw 70 278787587).toArray
def Y (t j : ℕ) : ℤ := sampleFactors[t*5+j]?.getD 0
def Z (t j : ℕ) : ℤ := sampleFactors[35+t*5+j]?.getD 0

def sampleMatrix : Matrix (Fin 17) (Fin 25) ℤ :=
  fun i j =>
    if i.val<7 then (Y i.val (j.val/5)*Z i.val (j.val%5))%1009
    else if i.val<12 then
      if j.val/5=i.val-7 then Z 0 (j.val%5) else 0
    else if j.val%5=i.val-12 then Y 0 (j.val/5) else 0

def sampleTrace : List (Pivot 17 25) := [
  ⟨0,0,0,506,true⟩,⟨1,1,1,753,true⟩,⟨2,2,2,50,true⟩,
  ⟨3,3,3,185,true⟩,⟨4,4,4,101,true⟩,⟨5,5,5,549,true⟩,
  ⟨6,6,6,450,true⟩,⟨7,7,7,63,true⟩,⟨8,12,8,283,true⟩,
  ⟨9,13,9,454,true⟩,⟨10,12,10,312,true⟩,⟨11,14,11,603,true⟩,
  ⟨12,15,12,162,true⟩,⟨13,13,15,963,true⟩,⟨14,14,20,612,true⟩]

def pivotCols : Fin 15 → Fin 25 :=
  ![0,1,2,3,4,5,6,7,8,9,10,11,12,15,20]

def sampleReduced : Table 17 25 :=
  (run (ofMatrix sampleMatrix) sampleTrace).getD (ofMatrix sampleMatrix)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_run : run (ofMatrix sampleMatrix) sampleTrace=some sampleReduced := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_units : ∀ i j : Fin 15,
    (entry sampleReduced (Fin.castLE (by decide : 15≤17) i) (pivotCols j) : F)=
      if i=j then 1 else 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_tail : ∀ i : Fin 17,∀ j : Fin 25,
    15 ≤ i.val → (entry sampleReduced i j : F)=0 := by
  decide +kernel

theorem sample_equiv (v : Fin 25 → F) :
    Kills sampleReduced v ↔ Kills (ofMatrix sampleMatrix) v :=
  run_equiv _ _ _ sample_run v

end ActualCoreSample

#print axioms step_sound
#print axioms run_equiv
#print axioms solve_pivot_rows
#print axioms sample_run
#print axioms sample_units
#print axioms sample_tail
#print axioms sample_equiv

end ResearchVerification.Friedland.SquareH2.NormalizedReplay
