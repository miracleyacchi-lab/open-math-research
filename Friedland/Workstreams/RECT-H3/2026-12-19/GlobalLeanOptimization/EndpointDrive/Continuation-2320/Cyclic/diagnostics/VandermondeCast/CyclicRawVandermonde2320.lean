import ContactOpen
import Mathlib.LinearAlgebra.Vandermonde

namespace RectangularH3.G29OneTarget
open Matrix MvPolynomial
open scoped BigOperators

/-- Physically all Y and Z entries, with one labelled coordinate space. -/
abbrev RawYZ2320 := (Fin 608 × Fin 47) ⊕ (Fin 608 × Fin 75)

def rawYIndex2320 (q : Fin 608) (i : Fin 47) : RawYZ2320 := .inl (q,i)
def rawZIndex2320 (q : Fin 608) (i : Fin 75) : RawYZ2320 := .inr (q,i)
def rawYZSeed2320 : RawYZ2320 → ℂ
  | .inl (q,i) => (q.val : ℂ)^i.val
  | .inr (q,i) => (q.val : ℂ)^i.val

/-- A leading-row minor in the original affine entries, not a quotient
coordinate polynomial. The request must name distinct native labels. -/
theorem vand_raw_minor2320 {d n : ℕ}
    (slots : Fin n ↪ Fin 608) (hd : n≤d)
    (index : Fin 608 → Fin d → RawYZ2320)
    (hx : ∀ q i, rawYZSeed2320 (index q i) = (q.val : ℂ)^i.val) :
    Contact.Generic (fun z : RawYZ2320 → ℂ =>
      LinearIndependent ℂ (fun j : Fin n => fun i : Fin d => z (index (slots j) i))) := by
  classical
  let A : Matrix (Fin n) (Fin n) (MvPolynomial RawYZ2320 ℂ) :=
    fun i j => X (index (slots j) (Fin.castLE hd i))
  let v (j : Fin n) : ℂ := ((slots j).val : ℂ)
  have hv : Function.Injective v := fun _ _ h => slots.injective (Fin.ext (Nat.cast_injective h))
  have hA : A.map (eval rawYZSeed2320) = (vandermonde v)ᵀ := by
    ext i j
    change eval rawYZSeed2320 (X (index (slots j) (Fin.castLE hd i))) = v j ^ i.val
    simpa only [eval_X] using hx (slots j) (Fin.castLE hd i)
  have hp : A.det ≠ 0 := by
    intro he
    have hz : eval rawYZSeed2320 A.det = 0 := by rw [he,map_zero]
    rw [RingHom.map_det] at hz
    change (A.map (eval rawYZSeed2320)).det = 0 at hz
    rw [hA, det_transpose] at hz
    exact (det_vandermonde_ne_zero_iff.mpr hv) hz
  refine ⟨A.det,hp,?_⟩
  intro z hz
  rw [RingHom.map_det] at hz
  apply Fintype.linearIndependent_iff.mpr
  intro u hu
  have hh : (A.map (eval z)).mulVec u = 0 := by
    funext i
    have hi := congrFun hu (Fin.castLE hd i)
    change (∑ j, eval z (X (index (slots j) (Fin.castLE hd i))) * u j) = 0
    simpa only [eval_X, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      mul_comm] using hi
  have hu0 := eq_zero_of_mulVec_eq_zero hz hh
  intro i
  exact congrFun hu0 i

#print axioms vand_raw_minor2320
end RectangularH3.G29OneTarget
