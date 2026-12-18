import Mathlib.LinearAlgebra.Matrix.Nonsingular
import PacketReceiver

namespace RectangularH3.SmallWide.Split162
open Matrix RectangularH3.Packet
noncomputable section

variable {J O : Type*} [Fintype J] {m b d k : ℕ}

/-- Any one donor's independent literal coefficient vectors can be made
the first designated axes, simultaneously with prescribed ordinary axes.
The successor seed projections of all donor marks are held fixed.
This construction uses one left inverse, not one rank test per seat. -/
theorem one_donor_projected_axes
    (A : Matrix (Fin b) (Fin d) ℂ) (B : Matrix (Fin b) (Fin k) ℂ)
    (hAB : Function.Surjective (fun x : Fin b → ℂ => (vecMul x A, vecMul x B)))
    (seed : Matrix (Fin m) (Fin d) ℂ)
    (coeff : Matrix (Fin m) (Fin d) ℂ → J → Fin m → ℂ)
    (hc : LinearIndependent ℂ (coeff seed))
    (slots : J ⊕ O ≃ Fin k) :
    ∃ (Y : Matrix (Fin m) (Fin b) ℂ) (plain : O → Fin b → ℂ),
      Y*A=seed ∧
      (∀ j : J, vecMul (vecMul (coeff (Y*A) j) Y) B=axis (slots (.inl j))) ∧
      (∀ j : O, vecMul (plain j) B = axis (slots (.inr j))) := by
  classical
  let C : Matrix (Fin m) J ℂ := fun i j => coeff seed j i
  have hi : Function.Injective C.mulVec := Matrix.mulVec_injective_iff.mpr hc
  obtain ⟨L,hL⟩ := C.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let W : (J → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    (Pi.basisFun ℂ J).constr ℂ (fun j => axis (slots (.inl j)))
  let f := W.comp L
  let V : Matrix (Fin m) (Fin k) ℂ := (LinearMap.toMatrix' f)ᵀ
  have hV (j : J) : vecMul (coeff seed j) V = axis (slots (.inl j)) := by
    rw [Matrix.vecMul_transpose]
    change (LinearMap.toMatrix' f).mulVec (C.col j) = _
    rw [LinearMap.toMatrix'_mulVec, ← Matrix.mulVec_single_one C j]
    change W (L (C.mulVecLin (Pi.single j 1))) = _
    rw [show L (C.mulVecLin (Pi.single j 1)) = Pi.single j 1 from DFunLike.congr_fun hL _]
    rw [← Pi.basisFun_apply]
    simp [W]
  choose Y hY using fun i : Fin m => hAB (seed i,V i)
  choose P hP using fun i : O => hAB (0,axis (slots (.inr i)))
  have hA : (Matrix.of Y)*A=seed := by
    ext i j
    exact congrFun (congrArg Prod.fst (hY i)) j
  have hB : (Matrix.of Y)*B=V := by
    ext i j
    exact congrFun (congrArg Prod.snd (hY i)) j
  refine ⟨Matrix.of Y,P,hA,?_,fun j => congrArg Prod.snd (hP j)⟩
  intro j
  rw [hA,Matrix.vecMul_vecMul,hB,hV]

#print axioms one_donor_projected_axes
end
end RectangularH3.SmallWide.Split162
