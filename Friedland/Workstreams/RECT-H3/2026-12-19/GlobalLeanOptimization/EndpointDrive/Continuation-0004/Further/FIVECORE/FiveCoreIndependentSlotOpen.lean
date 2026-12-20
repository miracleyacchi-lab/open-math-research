import FiveCoreFirstThreePhysical
import FiveCoreSpareCoreMap

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix MvPolynomial
open scoped BigOperators

variable {G : Type*} [Fintype G] {m : G → ℕ} {B : ℕ}

abbrev reserveVariable (G : Type*) (m : G → ℕ) (B : ℕ) :=
  (Σ s, Fin (m s)) × (Fin 3 × Fin B)

def reserveSlotValue (z : reserveVariable G m B → ℂ) (s : G) :
    Matrix (Fin B) (Fin (m s) × Fin 3) ℂ :=
  fun k (j,l) => z (⟨s,j⟩,(l,k))

/-- The same source-slot variables encode independent tuples inside
every spare row, using the given exact private-coordinate allocation. -/
noncomputable def reserveSlotOpen
    (e : ∀ s, Fin (m s) × Fin 3 ↪ Fin B) :
    MvPolynomial (reserveVariable G m B) ℂ :=
  ∏ s : G, (Matrix.of (fun (i : Fin (m s) × Fin 3) (j : Fin (m s) × Fin 3) =>
    MvPolynomial.X ((⟨s,j.1⟩,(j.2,e s i)) : reserveVariable G m B))).det

private theorem reserveSlotOpen_eval
    (e : ∀ s, Fin (m s) × Fin 3 ↪ Fin B) (z : reserveVariable G m B → ℂ) :
    eval z (reserveSlotOpen e) =
      ∏ s : G, ((reserveSlotValue z s).submatrix (e s) id).det := by
  rw [reserveSlotOpen,map_prod]
  apply Finset.prod_congr rfl
  intro s _
  rw [(eval z).map_det,RingHom.mapMatrix_apply]
  congr 1
  apply Matrix.ext
  rintro i j
  simp [reserveSlotValue]

theorem reserveSlotOpen_nonzero (e : ∀ s, Fin (m s) × Fin 3 ↪ Fin B) :
    reserveSlotOpen e ≠ 0 := by
  classical
  let z : reserveVariable G m B → ℂ :=
    fun (j,l,k) => if k = e j.1 (j.2,l) then 1 else 0
  have he (s : G) : (reserveSlotValue z s).submatrix (e s) id = 1 := by
    apply Matrix.ext
    intro i j
    change (if e s i = e s j then (1:ℂ) else 0) = (1 : Matrix _ _ ℂ) i j
    simp only [Matrix.one_apply]
    by_cases H : i=j
    · subst j
      simp
    · have he : e s i ≠ e s j := fun q => H ((e s).injective q)
      simp [H,he]
  have h : eval z (reserveSlotOpen e) = 1 := by
    rw [reserveSlotOpen_eval]
    simp only [he,Matrix.det_one,Finset.prod_const_one]
  intro hz
  rw [hz,map_zero] at h
  exact zero_ne_one h

theorem reserveSlotOpen_independent
    (e : ∀ s, Fin (m s) × Fin 3 ↪ Fin B) (z : reserveVariable G m B → ℂ)
    (hz : eval z (reserveSlotOpen e) ≠ 0) (s : G) :
    Function.Injective (reserveSlotValue z s).mulVec := by
  classical
  rw [reserveSlotOpen_eval] at hz
  have hd := Finset.prod_ne_zero_iff.mp hz s (Finset.mem_univ _)
  have hi : Function.Injective ((reserveSlotValue z s).submatrix (e s) id).mulVec := by
    have hd' : (((reserveSlotValue z s).submatrix (e s) id)ᵀ).det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact hd
    exact physical_inj_of_transpose_surj _
      (Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd')))
  exact original_injective_of_submatrix (reserveSlotValue z s) (e s) (Equiv.refl _) hi

theorem reserveSlotOpen_linearIndependent
    (e : ∀ s, Fin (m s) × Fin 3 ↪ Fin B) (z : reserveVariable G m B → ℂ)
    (hz : eval z (reserveSlotOpen e) ≠ 0) (s : G) :
    LinearIndependent ℂ (reserveSlotValue z s).col := by
  apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
  have he : ⇑(Fintype.linearCombination ℂ (reserveSlotValue z s).col) =
      (reserveSlotValue z s).mulVec := by
    funext w k
    rw [Fintype.linearCombination_apply,Finset.sum_apply]
    change (∑ j, w j * reserveSlotValue z s k j) = ∑ j, reserveSlotValue z s k j * w j
    simp only [mul_comm]
  rw [he]
  exact reserveSlotOpen_independent e z hz s

#print axioms reserveSlotOpen_nonzero
#print axioms reserveSlotOpen_independent
end RectangularH3.FiveCorePoles.Cotangent
