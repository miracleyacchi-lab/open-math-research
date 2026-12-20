import SharedSpineRawNormalRankExtend
import SharedSpineActualMaximalMark
import SharedSpineOriginalNormalFamily

namespace RectangularH3.SharedSpine.Literal
open Matrix Polynomial Module
open scoped BigOperators

theorem oneLabelPencil_eval_zero_original {r d : ℕ}
    (x : Fin r → Fin d → ℂ) (s : Fin r) (u : Fin d → ℂ) :
    (fun t i => (oneLabelPencil x s u t i).eval 0) = x := by
  funext t i
  by_cases h : t = s <;> simp [oneLabelPencil, pencilValue, h]

/-- The original fixed-pivot family required by the true pure-lift derivative:
a maximal raw rank and maximal conormal rank on the regular raw stratum
suffice. No bound at exceptional roots of the pivot is assumed. -/
theorem contact_of_actual_two_maxima
    {a b c r : ℕ} {p n q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (ρ : Fin r → Vel a b) (w : Fin r → Fin c → ℂ) (s : Fin r)
    (U : Submodule ℂ (Vel a b)) (hρ : ρ s ∈ U)
    (N0 : RawIndex a b c → ℂ)
    (er : p ⊕ n ≃ RawArm a b c r) (ec : p ⊕ q ≃ RawIndex a b c)
    (hPivot : ((originalNormalMatrix x y z).submatrix
      (fun i => er (.inl i)) (fun j => ec (.inl j))).det ≠ 0)
    (hN0 : originalNormalMatrix x y z *ᵥ N0 = 0)
    (hMax : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ),
      (originalNormalMatrix x' y' z').rank ≤ Fintype.card p)
    (hMaxNormal : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ)
      (N : RawIndex a b c → ℂ),
      (originalNormalMatrix x' y' z').rank = Fintype.card p →
      originalNormalMatrix x' y' z' *ᵥ N = 0 →
      finrank ℂ (LinearMap.range (rawNormal N)) ≤ finrank ℂ (LinearMap.range (rawNormal N0)))
    (e : Fin c → ℂ) (v : Pair a b)
    (he : e ∈ LinearMap.ker (rawNormal N0))
    (hv : ∀ F ∈ LinearMap.range (rawNormal N0), F v = 0)
    (hPure : ∀ i j k, sumD x (fun t => (ρ t).1) y (fun t => (ρ t).2) z w i j k = v i j * e k) :
    let r₀ : U := ⟨ρ s,hρ⟩
    (U.subtype.dualMap.comp (rawThirdEval (x s) (y s) (rawNormal N0))).flip r₀ = 0 ∧
      ∀ η : U, (U.subtype.dualMap.comp (rawThirdEval (x s) (y s) (rawNormal N0))).flip η = 0 →
        (rawNormal N0 (z s)) (pairD (ρ s).1 η.val.1 (ρ s).2 η.val.2) = 0 := by
  classical
  let : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  apply contact_of_original_fixed_pivot_family x y z ρ w s U hρ N0 er ec e v he hv hPure
  intro η ζ
  let x' := oneLabelPencil x s η.val.1
  let y' := oneLabelPencil y s η.val.2
  let z' := oneLabelPencil z s ζ
  let A := actualNormalRows x' y' z'
  let B := A.submatrix (fun i => er (.inl i)) (fun j => ec (.inl j))
  let C := A.submatrix (fun i => er (.inl i)) (fun j => ec (.inr j))
  let D := A.submatrix (fun i => er (.inr i)) (fun j => ec (.inl j))
  let E := A.submatrix (fun i => er (.inr i)) (fun j => ec (.inr j))
  have hA₀ : A.map (Polynomial.evalRingHom 0) = originalNormalMatrix x y z := by
    rw [show A.map (Polynomial.evalRingHom 0) = _ from originalNormal_eval x' y' z' 0]
    simp [x',y',z',oneLabelPencil_eval_zero_original]
  have hB₀ : (B.map (Polynomial.evalRingHom 0)).det ≠ 0 := by
    have heq : B.map (Polynomial.evalRingHom 0) =
        (A.map (Polynomial.evalRingHom 0)).submatrix (fun i => er (.inl i))
          (fun j => ec (.inl j)) := rfl
    rw [heq,hA₀]
    exact hPivot
  refine ⟨B,C,D,E,Set.univ,?_,Set.infinite_univ,?_,hB₀,by rwa [hA₀],?_⟩
  · ext i j
    cases i <;> cases j <;> rfl
  · intro t _
    exact (originalNormal_eval x' y' z' t).symm ▸ hMax _ _ _
  · intro N hN
    let S : Set ℂ := {t | B.det.eval t ≠ 0}
    have hBNe : B.det ≠ 0 := by
      intro hz
      have h := (Polynomial.evalRingHom (0:ℂ)).map_det B
      change (Polynomial.evalRingHom 0) B.det = (B.map (Polynomial.evalRingHom 0)).det at h
      rw [hz,map_zero] at h
      exact hB₀ h.symm
    have hS : S.Infinite := (Polynomial.finite_setOfPred_isRoot hBNe).infinite_compl
    apply raw_normal_rank_bound_of_infinite N _ S hS
    intro t ht
    have hA := originalNormal_eval x' y' z' t
    have hn : (B.map (Polynomial.evalRingHom t)).det ≠ 0 := by
      have hl : B.det.eval t = (B.map (Polynomial.evalRingHom t)).det := (Polynomial.evalRingHom t).map_det B
      exact hl ▸ ht
    have hRankL : Fintype.card p ≤ (A.map (Polynomial.evalRingHom t)).rank := by
      have hl := Matrix.rank_submatrix_le (A.map (Polynomial.evalRingHom t))
        (fun i => er (.inl i)) (fun j => ec (.inl j))
      change (B.map (Polynomial.evalRingHom t)).rank ≤ _ at hl
      rwa [Matrix.rank_of_det_ne_zero hn] at hl
    have hMax' := hMax (fun t' i => (x' t' i).eval t)
      (fun t' i => (y' t' i).eval t) (fun t' i => (z' t' i).eval t)
    have hEq : (A.map (Polynomial.evalRingHom t)).rank = Fintype.card p := by
      exact Nat.le_antisymm (hA.symm ▸ hMax') hRankL
    have hN' : A.map (Polynomial.evalRingHom t) *ᵥ (fun i => (N i).eval t) = 0 := by
      have hAN : A *ᵥ N = 0 := hN
      funext i
      change (A.map (Polynomial.evalRingHom t) *ᵥ ((Polynomial.evalRingHom t) ∘ N)) i = 0
      rw [← (Polynomial.evalRingHom t).map_mulVec, hAN]
      exact map_zero _
    exact hMaxNormal _ _ _ _ (hA ▸ hEq) (hA ▸ hN')

#print axioms contact_of_actual_two_maxima
end RectangularH3.SharedSpine.Literal
