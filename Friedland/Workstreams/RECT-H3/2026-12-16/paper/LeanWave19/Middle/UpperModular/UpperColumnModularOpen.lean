import ContactColumns
import ModularLift

/-! Cover arbitrary rectangular ordinary and exceptional tests, with independent
witness specializations. The uneliminated matrices have integer polynomial
entries; modular nullspace dimensions are never promoted to complex ones. -/
namespace RectangularH3.Packet.Upper.Columns
open MvPolynomial Matrix
open scoped Matrix

variable {σ I J F : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [Field F] [CharZero F] {p : ℕ} [Fact p.Prime]

theorem int_rectangle_injective_of_mod (A : Matrix I J ℤ)
    (h : Function.Injective (A.map (Int.castRingHom (ZMod p))).mulVec) :
    Function.Injective (A.map (Int.castRingHom F)).mulVec := by
  have hs : Function.Surjective ((Aᵀ).map (Int.castRingHom (ZMod p))).mulVec :=
    (Contact.mulVec_injective_iff_transpose_surjective _).mp h
  have hz : Function.Surjective ((Aᵀ).map (Int.castRingHom F)).mulVec :=
    int_matrix_surjective_of_mod Aᵀ hs
  exact (Contact.mulVec_injective_iff_transpose_surjective _).mpr hz

/-- No square minor is selected by a Lean computation. The openness
certificate is produced from the rectangular test itself. -/
theorem modular_open_of_integral_chart (M : Matrix I J (MvPolynomial σ F))
    (A : Matrix I J ℤ) (x : σ → F)
    (hexact : M.map (eval x) = A.map (Int.castRingHom F))
    (h : Function.Injective (A.map (Int.castRingHom (ZMod p))).mulVec) :
    Contact.Generic (fun y : σ → F => Function.Injective (M.map (eval y)).mulVec) :=
  Contact.generic_injective M ⟨x,hexact.symm ▸ int_rectangle_injective_of_mod A h⟩

theorem simultaneous_integral_charts {T : Type*} [Fintype T]
    {U V : T → Type*} [∀ t,Fintype (U t)] [∀ t,Fintype (V t)]
    [∀ t,DecidableEq (V t)]
    (M : ∀ t, Matrix (U t) (V t) (MvPolynomial σ F))
    (A : ∀ t, Matrix (U t) (V t) ℤ) (x : T → σ → F)
    (hexact : ∀ t, (M t).map (eval (x t)) = (A t).map (Int.castRingHom F))
    (h : ∀ t, Function.Injective ((A t).map (Int.castRingHom (ZMod p))).mulVec) :
    Contact.Generic (fun y : σ → F => ∀ t, Function.Injective ((M t).map (eval y)).mulVec) :=
  Contact.generic_forall (fun t => modular_open_of_integral_chart (M t) (A t) (x t) (hexact t) (h t))

#print axioms int_rectangle_injective_of_mod
#print axioms modular_open_of_integral_chart
#print axioms simultaneous_integral_charts
end RectangularH3.Packet.Upper.Columns
