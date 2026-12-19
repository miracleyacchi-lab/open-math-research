import CoreFanReserveLift192
import SmallWideCoreCharts149

/-! A single nonzero chart for every private slot, and the exact
polynomial open-image argument used after imposing the independent slots. -/
namespace RectangularH3.FortyEight.SmallWide
instance coreFanComplexInfinite195 : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
open Matrix MvPolynomial
noncomputable section

variable {I S B V : Type*} [Fintype I] [DecidableEq I] [DecidableEq S]

def privateSlotMinor195 (A : I ↪ S × B) :
    Matrix I I (MvPolynomial (I × B) ℂ) :=
  fun i j => if (A i).1=(A j).1 then X (i,(A j).2) else 0

theorem privateSlotMinor_ne195 (A : I ↪ S × B) :
    (privateSlotMinor195 A).det ≠ 0 := by
  classical
  let p : I × B → ℂ := fun v => if v.2=(A v.1).2 then 1 else 0
  have he : (privateSlotMinor195 A).map (eval p) = 1 := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [privateSlotMinor195,p]
    · rw [Matrix.one_apply_ne hij]
      by_cases hr : (A i).1=(A j).1
      · have hc : (A j).2≠(A i).2 := by
          intro h
          exact hij (A.injective (Prod.ext hr h.symm))
        simp [privateSlotMinor195,p,hr,hc]
      · simp [privateSlotMinor195,hr]
  intro h
  have hd := (eval p).map_det (privateSlotMinor195 A)
  rw [h,map_zero,RingHom.mapMatrix_apply,he,Matrix.det_one] at hd
  exact zero_ne_one hd

def supportedPrivate195 (A : I ↪ S × B) (p : I × B → ℂ)
    (i : I) (slot : S × B) : ℂ :=
  if (A i).1=slot.1 then p (i,slot.2) else 0

theorem privateSlot_independent195 (A : I ↪ S × B) (p : I × B → ℂ)
    (hp : eval p (privateSlotMinor195 A).det ≠ 0) :
    LinearIndependent ℂ (supportedPrivate195 A p) := by
  apply Fintype.linearIndependent_iff.mpr
  intro coef hz
  let C := (privateSlotMinor195 A).map (eval p)
  have hdet : C.det ≠ 0 := by
    dsimp only [C]
    rw [←RingHom.mapMatrix_apply,←RingHom.map_det]
    exact hp
  have hinj := Matrix.vecMul_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det C).mpr (Ne.isUnit hdet))
  have hC : vecMul coef C=vecMul 0 C := by
    rw [Matrix.zero_vecMul]
    ext j
    have h := congrFun hz (A j)
    simpa only [C,Matrix.vecMul, dotProduct, Matrix.map_apply, privateSlotMinor195,
      apply_ite (eval p),map_zero,eval_X,supportedPrivate195,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul, Pi.zero_apply] using h
  intro i
  exact congrFun (hinj hC) i

variable {X Y : Type*}

/-- Surjective polynomial prescriptions remain dominant after any one
nonzero open constraint on the input: choose both guards by a product,
not by choosing unrelated input tuples. -/
theorem generic_prescribe_preserving195
    (mapPoly : Y → MvPolynomial X ℂ)
    (surj : Function.Surjective (fun p : X → ℂ => fun y => eval p (mapPoly y)))
    (inputGuard : MvPolynomial X ℂ) (hi : inputGuard ≠ 0)
    (outputGuard : MvPolynomial Y ℂ) (ho : outputGuard ≠ 0) :
    ∃ p : X → ℂ, eval p inputGuard ≠ 0 ∧
      eval (fun y => eval p (mapPoly y)) outputGuard ≠ 0 := by
  let Q := aeval mapPoly outputGuard
  have evalQ (p : X → ℂ) : eval p Q = eval (fun y => eval p (mapPoly y)) outputGuard := by
    have hm : (aeval p).comp (aeval mapPoly) = aeval (fun y => eval p (mapPoly y)) := by
      ext y
      simp only [AlgHom.comp_apply, aeval_X, aeval_eq_eval]
    exact congrArg (fun m : MvPolynomial Y ℂ →ₐ[ℂ] ℂ => m outputGuard) hm
  have hQ : Q ≠ 0 := by
    intro e
    apply ho
    apply MvPolynomial.funext
    intro y
    obtain ⟨p,rfl⟩ := surj y
    rw [←evalQ,e,map_zero,map_zero]
  have hh : inputGuard*Q ≠ 0 := mul_ne_zero hi hQ
  obtain ⟨p,hp⟩ : ∃ p : X → ℂ, eval p (inputGuard*Q) ≠ 0 := by
    by_contra! h
    apply hh
    exact MvPolynomial.funext (fun p => by rw [h,map_zero])
  rw [map_mul,evalQ] at hp
  exact ⟨p,left_ne_zero_of_mul hp,right_ne_zero_of_mul hp⟩

theorem core_private_prescriptions195 (A : I ↪ S × B)
    (mapPoly : V → MvPolynomial (I × B) ℂ)
    (surj : Function.Surjective (fun p : I × B → ℂ => fun y => eval p (mapPoly y)))
    (guard : MvPolynomial V ℂ) (hg : guard ≠ 0) :
    ∃ p : I × B → ℂ, LinearIndependent ℂ (supportedPrivate195 A p) ∧
      eval (fun y => eval p (mapPoly y)) guard ≠ 0 := by
  obtain ⟨p,hp,hg⟩ := generic_prescribe_preserving195 mapPoly surj
    (privateSlotMinor195 A).det (privateSlotMinor_ne195 A) guard hg
  exact ⟨p,privateSlot_independent195 A p hp,hg⟩

#print axioms privateSlot_independent195
#print axioms core_private_prescriptions195
end
end RectangularH3.FortyEight.SmallWide
