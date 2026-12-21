import BandExactKernelStep
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.LowDeficit.BAND

open Matrix

variable {K : Type*} [Field K] {c e f l : Nat}

/-- In each step the window reader consumes the old carry and exactly the
fresh slice coordinates. Old slices behind the window remain represented.
They are absent from the next window functional, not discarded from the
solution space. -/
abbrev introduced (cap : ℕ → ℕ) (j : ℕ) :=
  { i : Fin c // cap j ≤ i.val ∧ i.val < cap (j+1) }

abbrev windowVars (cap dim : ℕ → ℕ) (j : ℕ) :=
  Fin (dim j) ⊕ (introduced (c:=c) cap j × Fin f)

noncomputable def bandPreRead1104 (cap dim : ℕ → ℕ) (j : ℕ)
    (fresh : (i : Fin c) → Matrix (Fin e) (Fin f) K)
    (old : (Fin (dim j) → K) → Fin c → Fin e → K)
    (x : windowVars (c:=c) (f:=f) cap dim j → K) (i : Fin c) : Fin e → K :=
  if hOld : i.val < cap j then
    old (x ∘ Sum.inl) i
  else if hNew : i.val < cap (j+1) then
    (fresh i).mulVec fun k => x (.inr (⟨i, Nat.le_of_not_gt hOld, hNew⟩, k))
  else 0

noncomputable def bandAllRead1104 (cap dim : ℕ → ℕ)
    (fresh : (i : Fin c) → Matrix (Fin e) (Fin f) K)
    (B : (j : ℕ) → Matrix (windowVars (c:=c) (f:=f) cap dim j) (Fin (dim (j+1))) K) :
    (j : ℕ) → (Fin (dim j) → K) → Fin c → Fin e → K
  | 0, _, _ => 0
  | j+1, x, i => bandPreRead1104 cap dim j fresh (bandAllRead1104 cap dim fresh B j)
      ((B j).mulVec x) i

/-- The exact numeric step check needed by the terminal argument: every
kernel vector of the actual compressed window is recovered from its
retained kernel columns. No injectivity requirement on a single visible
slice is imposed. In particular, old retired slices stay in the conclusion. -/
theorem bandAllRead_represents1104
    (cap dim : ℕ → ℕ)
    (fresh : (i : Fin c) → Matrix (Fin e) (Fin f) K)
    (B : (j : ℕ) → Matrix (windowVars (c:=c) (f:=f) cap dim j) (Fin (dim (j+1))) K)
    (test : ℕ → (Fin c → Fin e → K) → Fin l → K)
    (u : Fin c → Fin e → K) (n : ℕ)
    (empty : cap 0 = 0)
    (hFresh : ∀ i, ∃ ξ, (fresh i).mulVec ξ = u i)
    (hTest : ∀ j < n, test j u = 0)
    (hSupport : ∀ j < n, ∀ (r s : Fin c → Fin e → K),
      (∀ i : Fin c, i.val < cap (j+1) → r i = s i) → test j r = test j s)
    (hKernel : ∀ j < n, ∀ x : windowVars (c:=c) (f:=f) cap dim j → K,
      test j (bandPreRead1104 cap dim j fresh (bandAllRead1104 cap dim fresh B j) x) = 0 →
      ∃ z, (B j).mulVec z = x) :
    ∀ j ≤ n, ∃ x : Fin (dim j) → K,
      ∀ i : Fin c, i.val < cap j → bandAllRead1104 cap dim fresh B j x i = u i := by
  classical
  let ξ (i : Fin c) := Classical.choose (hFresh i)
  have hξ (i : Fin c) : (fresh i).mulVec (ξ i) = u i := Classical.choose_spec (hFresh i)
  intro j
  induction j with
  | zero =>
      intro _
      refine ⟨0, ?_⟩
      intro i hi
      rw [empty] at hi
      omega
  | succ j ih =>
      intro hj
      have hj' : j < n := hj
      obtain ⟨old, hold⟩ := ih (Nat.le_of_lt hj')
      let v : windowVars (c:=c) (f:=f) cap dim j → K :=
        Sum.elim old (fun p => ξ p.1.val p.2)
      have hprefix (i : Fin c) (hi : i.val < cap (j+1)) :
          bandPreRead1104 cap dim j fresh (bandAllRead1104 cap dim fresh B j) v i = u i := by
        rw [bandPreRead1104]
        split
        · rename_i h
          change bandAllRead1104 cap dim fresh B j old i = u i
          exact hold i h
        · change (fresh i).mulVec (ξ i) = u i
          exact hξ i
      have hv : test j
          (bandPreRead1104 cap dim j fresh (bandAllRead1104 cap dim fresh B j) v) = 0 :=
        (hSupport j hj' _ _ hprefix).trans (hTest j hj')
      obtain ⟨z,hz⟩ := hKernel j hj' v hv
      refine ⟨z, fun i hi => ?_⟩
      rw [bandAllRead1104, hz]
      exact hprefix i hi

theorem bandAllRead_zero1104
    (cap dim : ℕ → ℕ)
    (fresh : (i : Fin c) → Matrix (Fin e) (Fin f) K)
    (B : (j : ℕ) → Matrix (windowVars (c:=c) (f:=f) cap dim j) (Fin (dim (j+1))) K) :
    ∀ j (x : Fin (dim j) → K), x=0 → bandAllRead1104 cap dim fresh B j x = 0 := by
  intro j
  induction j with
  | zero => intro x _; rfl
  | succ j ih =>
      intro x hx
      subst x
      funext i
      rw [bandAllRead1104, Matrix.mulVec_zero, bandPreRead1104]
      split
      · have h : ((0 : windowVars (c:=c) (f:=f) cap dim j → K) ∘ Sum.inl) = 0 := by
          funext a
          rfl
        rw [ih _ h]
      · split
        · exact Matrix.mulVec_zero _
        · rfl

/-- Zero final carry and full frontier close all slices, including those
which no longer meet the last window. -/
theorem bandAllRead_terminal1104
    (cap dim : ℕ → ℕ)
    (fresh : (i : Fin c) → Matrix (Fin e) (Fin f) K)
    (B : (j : ℕ) → Matrix (windowVars (c:=c) (f:=f) cap dim j) (Fin (dim (j+1))) K)
    (test : ℕ → (Fin c → Fin e → K) → Fin l → K)
    (u : Fin c → Fin e → K) (n : ℕ)
    (h0 : cap 0 = 0) (hcap : cap n = c) (hzero : dim n = 0)
    (hFresh : ∀ i, ∃ ξ, (fresh i).mulVec ξ = u i)
    (hTest : ∀ j < n, test j u = 0)
    (hSupport : ∀ j < n, ∀ (r s : Fin c → Fin e → K),
      (∀ i : Fin c, i.val < cap (j+1) → r i = s i) → test j r = test j s)
    (hKernel : ∀ j < n, ∀ x : windowVars (c:=c) (f:=f) cap dim j → K,
      test j (bandPreRead1104 cap dim j fresh (bandAllRead1104 cap dim fresh B j) x) = 0 →
      ∃ z, (B j).mulVec z = x) : u = 0 := by
  obtain ⟨x,hx⟩ := bandAllRead_represents1104 cap dim fresh B test u n h0 hFresh hTest
    hSupport hKernel n le_rfl
  have hz : x = 0 := by
    funext i
    have hi := i.isLt
    omega
  have hread := bandAllRead_zero1104 cap dim fresh B n x hz
  funext i
  have hi : i.val < cap n := hcap.symm ▸ i.isLt
  exact (hx i hi).symm.trans (congrFun hread i)

#print axioms bandAllRead_terminal1104
#print axioms bandAllRead_represents1104
#print axioms bandAllRead_zero1104
end RectangularH3.LowDeficit.BAND
