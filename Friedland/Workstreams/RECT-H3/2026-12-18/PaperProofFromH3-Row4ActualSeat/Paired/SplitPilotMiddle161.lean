import SplitPilotTicket160
import Mathlib.LinearAlgebra.Matrix.Nonsingular

namespace RectangularH3.SmallWide.Split161.Pilot09
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split160.Pilot09
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.Packet Matrix Submodule
noncomputable section

abbrev Repair := Fin 2 ⊕ Fin 13

def repairCoeffs (E : Fin 26 ⊕ Fin 14 ≃ Fin 40)
    (X : Matrix (Fin 40) (Fin 26) ℂ) : Repair → (Fin 40 → ℂ) :=
  Sum.elim (fun j => Pi.single (unit j) 1)
    (fun t => coreMask 15 (donorFrame E X (survivor t)))

def seatAxis : (Repair ⊕ Fin 12) ≃ Fin 27 :=
  (Equiv.sumCongr (finSumFinEquiv : Fin 2 ⊕ Fin 13 ≃ Fin 15) (Equiv.refl (Fin 12))).trans finSumFinEquiv

/-- With the donor's actual successor projection kept at the fixed
moment seed, the 15 genuine coefficients can be sent to fifteen separate
middle axes. The other twelve axes are the ordinary completion marks. -/
theorem pilot_repair_axis_realization
    (A : Matrix (Fin 66) (Fin 26) ℂ) (B : Matrix (Fin 66) (Fin 27) ℂ)
    (hAB : Function.Surjective (fun x : Fin 66 → ℂ => (vecMul x A, vecMul x B))) :
    ∃ (E : Fin 26 ⊕ Fin 14 ≃ Fin 40)
      (Y : Matrix (Fin 40) (Fin 66) ℂ) (O : Fin 12 → Fin 66 → ℂ),
      (∀ j, outPart E j = fixed j) ∧ Y*A=seed ∧
      (∀ j : Repair,
        vecMul (vecMul (repairCoeffs E (Y*A) j) Y) B = axis (seatAxis (.inl j))) ∧
      (∀ j : Fin 12, vecMul (O j) B = axis (seatAxis (.inr j))) := by
  classical
  obtain ⟨E,hE,_,hC⟩ := literal_donor13_slot09
  let C : Matrix (Fin 40) Repair ℂ := fun i j => repairCoeffs E seed j i
  have hi : Function.Injective C.mulVec := Matrix.mulVec_injective_iff.mpr hC
  obtain ⟨L,hL⟩ := C.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let W : (Repair → ℂ) →ₗ[ℂ] (Fin 27 → ℂ) :=
    (Pi.basisFun ℂ Repair).constr ℂ (fun j => axis (seatAxis (.inl j)))
  let f := W.comp L
  let V : Matrix (Fin 40) (Fin 27) ℂ := (LinearMap.toMatrix' f)ᵀ
  have hV (j : Repair) : vecMul (repairCoeffs E seed j) V = axis (seatAxis (.inl j)) := by
    rw [Matrix.vecMul_transpose]
    change (LinearMap.toMatrix' f).mulVec (C.col j) = _
    rw [LinearMap.toMatrix'_mulVec, ← Matrix.mulVec_single_one C j]
    change W (L (C.mulVecLin (Pi.single j 1))) = _
    rw [show L (C.mulVecLin (Pi.single j 1)) = Pi.single j 1 from DFunLike.congr_fun hL _]
    rw [← Pi.basisFun_apply]
    simp [W]
  choose Y hY using fun i : Fin 40 => hAB (seed i,V i)
  choose O hO using fun i : Fin 12 => hAB (0,axis (seatAxis (.inr i)))
  have hA : (Matrix.of Y)*A=seed := by
    ext i j
    exact congrFun (congrArg Prod.fst (hY i)) j
  have hB : (Matrix.of Y)*B=V := by
    ext i j
    exact congrFun (congrArg Prod.snd (hY i)) j
  refine ⟨E,Matrix.of Y,O,hE,hA,?_,fun j => congrArg Prod.snd (hO j)⟩
  intro j
  rw [hA,Matrix.vecMul_vecMul,hB,hV]

#print axioms pilot_repair_axis_realization
end
end RectangularH3.SmallWide.Split161.Pilot09
