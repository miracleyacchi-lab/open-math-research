import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionNormalizedReplay

/-! Exact substitution after a checked row reduction.
Every original kernel vector factors through the columns retained by
the trace. The same substitution applies to mixed equations and to
the second stage of border elimination. No rank of an unused
residual row space is required. -/
namespace ResearchVerification.Friedland.SquareH2.ResidualSubstitution

open Matrix NormalizedReplay
open scoped BigOperators

section General

variable {r c : ℕ} {P U : Type} [Fintype P] [Fintype U]
variable [DecidableEq P] [DecidableEq U]

/-- Reconstruction in the original column numbering. The pivot
block is -R[pivot,free], and the free block is the identity. -/
def basis (R : Table r c) (e : P ⊕ U ≃ Fin c) (row : P → Fin r) :
    Matrix (Fin c) U F :=
  fun i j => match e.symm i with
    | .inl p => -(entry R (row p) (e (.inr j)) : F)
    | .inr u => if u=j then 1 else 0

omit [Fintype P] [Fintype U] [DecidableEq P] in
theorem basis_pivot (R : Table r c) (e : P ⊕ U ≃ Fin c)
    (row : P → Fin r) (p : P) (j : U) :
    basis R e row (e (.inl p)) j =
      -(entry R (row p) (e (.inr j)) : F) := by
  simp [basis]

omit [Fintype P] [Fintype U] [DecidableEq P] in
theorem basis_free (R : Table r c) (e : P ⊕ U ≃ Fin c)
    (row : P → Fin r) (i j : U) :
    basis R e row (e (.inr i)) j=if i=j then 1 else 0 := by
  simp [basis]

def freeVec (e : P ⊕ U ≃ Fin c) (v : Fin c → F) : U → F :=
  fun j => v (e (.inr j))

/-- All kernel vectors, not merely the displayed basis vectors,
are accounted for by the actual verified pivot equations. -/
theorem reconstruct (R : Table r c) (e : P ⊕ U ≃ Fin c)
    (row : P → Fin r)
    (hunit : ∀ i j : P,(entry R (row i) (e (.inl j)) : F)=
      if i=j then 1 else 0)
    (v : Fin c → F) (hv : Kills R v) :
    v=(basis R e row).mulVec (freeVec e v) := by
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  rcases i with p|u
  · rw [solve_pivot_rows R e row hunit v hv p]
    change -(∑ j : U,(entry R (row p) (e (.inr j)) : F)*v (e (.inr j))) =
      ∑ j : U,basis R e row (e (.inl p)) j*freeVec e v j
    simp only [basis_pivot,freeVec,neg_mul,Finset.sum_neg_distrib]
  · change v (e (.inr u)) =
      ∑ j : U,basis R e row (e (.inr u)) j*freeVec e v j
    simp [basis_free,freeVec,ite_mul]

theorem reconstruct_replay (A R : Table r c) (tr : List (Pivot r c))
    (h : run A tr=some R) (e : P ⊕ U ≃ Fin c) (row : P → Fin r)
    (hunit : ∀ i j : P,(entry R (row i) (e (.inl j)) : F)=
      if i=j then 1 else 0)
    (v : Fin c → F) (hv : (asMod A).mulVec v=0) :
    v=(basis R e row).mulVec (freeVec e v) :=
  reconstruct R e row hunit v
    ((run_equiv A R tr h v).mpr ((kills_iff A v).mpr hv))

/-- The mixed constraints are transported by actual matrix
multiplication, not by an independently claimed residual rank. -/
omit [Fintype P] [DecidableEq P] in
theorem substituted_zero {I : Type} (M : Matrix I (Fin c) F)
    (R : Table r c) (e : P ⊕ U ≃ Fin c) (row : P → Fin r)
    (v : Fin c → F)
    (hparam : v=(basis R e row).mulVec (freeVec e v))
    (hM : M.mulVec v=0) :
    (M*basis R e row).mulVec (freeVec e v)=0 := by
  rw [← Matrix.mulVec_mulVec,← hparam]
  exact hM

omit [Fintype P] [DecidableEq P] in
theorem zero_of_free (R : Table r c) (e : P ⊕ U ≃ Fin c)
    (row : P → Fin r) (v : Fin c → F)
    (hparam : v=(basis R e row).mulVec (freeVec e v))
    (hz : freeVec e v=0) : v=0 := by
  rw [hparam,hz,Matrix.mulVec_zero]

end General

section Slices

variable {K : Type} [Field K]
variable {I U C M : Type} [Fintype I] [Fintype U] [Fintype C]

/-- The actual mixed constraints sum the contributions from the
transformed first slices. Substitution can be done one slice at a
time before forming the mixed residual system. -/
theorem sum_substitution (A : I → Matrix M C K)
    (B : I → Matrix C U K) (v : I → C → K)
    (w : I → U → K) (hv : ∀ i,v i=(B i).mulVec (w i))
    (h : ∀ m, (∑ i : I,(A i).mulVec (v i) m)=0) :
    ∀ m, (∑ i : I,(A i*B i).mulVec (w i) m)=0 := by
  intro m
  calc
    _ = ∑ i : I,(A i).mulVec (v i) m := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Matrix.mulVec_mulVec,← hv i]
    _ = 0 := h m

/-- A verified second-stage free-coordinate kernel test suffices:
all first-stage pivot coordinates follow from reconstruction.
This lemma is independent of how the residual test is obtained. -/
omit [Fintype I] [Fintype C] in
theorem two_stage_zero (B : I → Matrix C U K)
    (v : I → C → K) (w : I → U → K)
    (hv : ∀ i,v i=(B i).mulVec (w i))
    (hw : ∀ i,w i=0) : ∀ i,v i=0 := by
  intro i
  rw [hv i,hw i,Matrix.mulVec_zero]

end Slices

section ActualCoreSample

open NormalizedReplay

def ordered : Fin 25 → Fin 25 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,15,20,13,14,16,17,18,19,21,22,23,24]
def inverse : Fin 25 → Fin 25 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,15,16,13,17,18,19,20,14,21,22,23,24]

def perm : Fin 25 ≃ Fin 25 where
  toFun := ordered
  invFun := inverse
  left_inv := by
    have H : ∀ i : Fin 25,inverse (ordered i)=i := by decide +kernel
    exact H
  right_inv := by
    have H : ∀ i : Fin 25,ordered (inverse i)=i := by decide +kernel
    exact H

def sampleColumns : Fin 15 ⊕ Fin 10 ≃ Fin 25 :=
  finSumFinEquiv.trans perm

def sampleRows : Fin 15 → Fin 17 :=
  Fin.castLE (by decide : 15 ≤ 17)

theorem sample_unit_cols : ∀ i j : Fin 15,
    (entry sampleReduced (sampleRows i) (sampleColumns (.inl j)) : F)=
      if i=j then 1 else 0 := by
  have h : ∀ j : Fin 15,sampleColumns (.inl j)=pivotCols j := by
    decide +kernel
  intro i j
  rw [h j]
  exact sample_units i j

def sampleBasis : Matrix (Fin 25) (Fin 10) F :=
  basis sampleReduced sampleColumns sampleRows

/-- This proves the complete necessary kernel parametrization
for the first marked slice of the actual (9,217,217) witness. -/
theorem actual_core_param (v : Fin 25 → F)
    (hv : (asMod (ofMatrix sampleMatrix)).mulVec v=0) :
    v=sampleBasis.mulVec (freeVec sampleColumns v) :=
  reconstruct_replay _ _ sampleTrace sample_run sampleColumns sampleRows
    sample_unit_cols v hv

end ActualCoreSample

#print axioms reconstruct_replay
#print axioms substituted_zero
#print axioms sum_substitution
#print axioms two_stage_zero
#print axioms actual_core_param
end ResearchVerification.Friedland.SquareH2.ResidualSubstitution
