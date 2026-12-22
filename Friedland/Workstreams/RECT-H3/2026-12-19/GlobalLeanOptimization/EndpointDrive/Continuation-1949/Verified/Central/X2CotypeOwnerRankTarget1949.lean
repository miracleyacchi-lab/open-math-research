import X2CotypeOwnerRawAdmission1444

namespace RectangularH3.X2
open Matrix

variable {K B T J A D U E H V₁ V₂ V₃ N : Type*} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T] [Fintype A]
  [Fintype V₁] [Fintype V₂] [Fintype V₃]
local notation "F" => (B ⊕ T)
local notation "Slot" => CotypeOwnerSlot1444 B T J A D U E H V₁ V₂ V₃

/-- Realize independent target columns through the actual physical
banks, changing only the original target coefficients and retaining the
exact same source determinant and all original slope data. -/
theorem x2_cotype_owner_rank_target1949 (t : Slot → K) (star : T)
    (e : F ≃ A ⊕ (D ⊕ U) ⊕ E)
    (Next : Matrix N V₁ K) (Out : Matrix N V₂ K) (Own : Matrix N V₃ K)
    (hs : (cotypeOwnerSource1444 t star e).det ≠ 0)
    (c : A ⊕ (D ⊕ U) ⊕ E → N → K) (hc : LinearIndependent K c)
    (hN : ∀ i, c (.inl i) ∈ Next.mulVecLin.range)
    (hO : ∀ i, c (.inr (.inl i)) ∈ Out.mulVecLin.range)
    (hE : ∀ i, c (.inr (.inr i)) ∈ Own.mulVecLin.range) :
    ∃ X : Matrix V₁ A K, ∃ Y : Matrix V₂ (D ⊕ U) K, ∃ Z : Matrix V₃ E K,
      Function.Injective (cotypeOwnerFrame1444
        (x2SetCotypeOwnerTarget1444 t X Y Z) star e Next Out Own).mulVec := by
  classical
  choose x hx using hN
  choose y hy using hO
  choose z hz using hE
  let X : Matrix V₁ A K := fun i j => x j i
  let Y : Matrix V₂ (D ⊕ U) K := fun i j => y j i
  let Z : Matrix V₃ E K := fun i j => z j i
  let M := (cotypeTarget1419 Next Out Own X Y Z).submatrix id e
  have hm (j : F) : M.col j = c (e j) := by
    funext i
    change cotypeTarget1419 Next Out Own X Y Z i (e j) = c (e j) i
    rcases e j with (l|(l|l))
    · exact congrFun (hx l) i
    · exact congrFun (hy l) i
    · exact congrFun (hz l) i
  have hm' : M.col = c ∘ e := funext hm
  have hi : Function.Injective M.mulVec := Matrix.mulVec_injective_iff.mpr (by
    rw [hm']
    exact hc.comp e e.injective)
  let S := cotypeOwnerSource1444 t star e
  have ha : Function.Injective S.adjugate.mulVec := by
    intro x' y' h
    have h' := congrArg S.mulVec h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h'
    exact smul_right_injective _ hs h'
  refine ⟨X,Y,Z,?_⟩
  change Function.Injective (M * S.adjugate).mulVec
  intro u v huv
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at huv
  exact ha (hi huv)

#print axioms x2_cotype_owner_rank_target1949
end RectangularH3.X2
