import ResearchVerification.Friedland.SatelliteJetLift
import ResearchVerification.Friedland.SatelliteCrossCertificates

/-! Integer certificate interface for the actual first-order satellite
proof. A modular dependency alone is insufficient in characteristic
zero. The dependency matrix is checked over the integers, and only
the augmented full-rank witness is checked modulo 101. -/

namespace ResearchVerification.Friedland.SatelliteIntegerJet

open MvPolynomial SatelliteJetLift GroupedCollisionGlue
open scoped BigOperators

variable {I U V : Type} [Fintype I] [DecidableEq I] [Fintype U] [Fintype V]

def augmentedZero (A B : Matrix I U ℤ) (W : Matrix U V ℤ) :
    Matrix I (U ⊕ V) ℤ :=
  fun i j => j.elim (A i) ((B*W) i)

/-- Integer dependencies and the genuine modular right inverse yield
a nonzero complex perturbation of the original polynomial matrix. -/
theorem checked_lift (A B D : Matrix I U ℤ) (W : Matrix U V ℤ)
    (inv : Matrix (U ⊕ V) I ℤ)
    (hW : A*W=0)
    (hInv : (augmentedZero A B W).map (Int.castRingHom (ZMod 101)) *
      inv.map (Int.castRingHom (ZMod 101))=1) :
    ∃ e : ℂ,e ≠ 0 ∧ Function.Surjective
      ((quadratic (A.map (Int.castRingHom ℂ)) (B.map (Int.castRingHom ℂ))
        (D.map (Int.castRingHom ℂ))).map (eval (fun _ => e))).mulVec := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  let f := Int.castRingHom ℂ
  have hw : A.map f*W.map f=0 := by
    rw [← Matrix.map_mul,hW]
    ext i j
    simp [Matrix.map_apply]
  have he : (augmentedZero A B W).map f =
      Matrix.of (fun i (j : U ⊕ V) =>
        j.elim ((A.map f) i) (((B.map f)*(W.map f)) i)) := by
    rw [← Matrix.map_mul]
    ext i j
    cases j <;> rfl
  have hs := modular_right_inverse_lift 101 (augmentedZero A B W) inv hInv
  rw [he] at hs
  exact actual_quadratic_witness (A.map f) (B.map f) (D.map f) (W.map f) hw hs

/-- Entrywise finite checks of the two required matrix identities.
The first is an integer identity, the second only a modular identity. -/
theorem checked_entries (A B D : Matrix I U ℤ) (W : Matrix U V ℤ)
    (inv : Matrix (U ⊕ V) I ℤ)
    (hW : ∀ (i : I) (j : V),(A*W : Matrix I V ℤ) i j=0)
    (hInv : ∀ i j : I,
      (((augmentedZero A B W*inv : Matrix I I ℤ) i j : ℤ) : ZMod 101)=
        if i=j then 1 else 0) :
    ∃ e : ℂ,e ≠ 0 ∧ Function.Surjective
      ((quadratic (A.map (Int.castRingHom ℂ)) (B.map (Int.castRingHom ℂ))
        (D.map (Int.castRingHom ℂ))).map (eval (fun _ => e))).mulVec := by
  apply checked_lift A B D W inv
  · ext i j
    exact hW i j
  · rw [← Matrix.map_mul]
    ext i j
    simpa [Matrix.map_apply,Matrix.one_apply] using hInv i j

#print axioms checked_entries

end ResearchVerification.Friedland.SatelliteIntegerJet
