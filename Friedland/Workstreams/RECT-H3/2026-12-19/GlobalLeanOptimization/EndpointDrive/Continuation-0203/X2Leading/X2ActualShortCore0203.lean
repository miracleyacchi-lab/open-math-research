import X2ActualShortWitness0203
import X2PhysicalLeadingConsumption0203

namespace RectangularH3.X2
open TensorProduct LinearMap
open scoped BigOperators

variable {k B E I J U D Z : Type*} [Field k] [Fintype B] [Fintype E]
variable [Fintype I] [Fintype J] [DecidableEq J] [Fintype D] [Fintype U]
variable [AddCommGroup Z] [Module k Z]

/-- Exact short (78) core dimension from the original primary (69)
columns and a fitted secondary bank. All secondary stripe directions
are killed by the very same third projection used to prove leading rank. -/
theorem literal_short_core_rank_0203 {A : Type*} {F : A → Type*}
    [Fintype A] [∀ a,Fintype (F a)]
    (sl : B ⊕ E → k) (eval : U → B ⊕ E)
    (z : B ⊕ E → J → k) (third : (J → k) →ₗ[k] Z) (w : D → B → k)
    (hsl : Function.Injective sl)
    (hw : LinearIndependent k w) (hm : ∀ d, ∑ l, w d l = 0)
    (hz : LinearIndependent k (third ∘ z ∘ eval))
    (hK : 1 + Fintype.card D ≤ Module.finrank k (I → k))
    (x2 : ∀ a, F a → I → k) (z2 : A → J → k)
    (hz2 : LinearIndependent k z2) (hx2 : ∀ a, LinearIndependent k (x2 a))
    (hkill : ∀ a, third (z2 a) = 0) :
    ∃ Q : LiteralDonor0134 k B E I J,
      Q.slope = sl ∧ Q.speed = sl ∧ Q.z = z ∧
      Module.finrank k (Submodule.span k (Set.range
        (Sum.elim
          (fun a : Sigma F => fun ij : I × J => x2 a.1 a.2 ij.1 * z2 a.1 ij.2)
          (fun a : Sigma (fun _ : U => Option D) =>
            match a.2 with
            | none => ordinary0134 Q (eval a.1)
            | some d => primaryDifference0134 Q (eval a.1) (w d))))) =
        Fintype.card (Sigma F) + Fintype.card (Sigma (fun _ : U => Option D)) := by
  obtain ⟨Q,hQsl,hQv,hQz,hLead⟩ :=
    literal_short_leading_projected_rank_0203 sl eval z third w hsl hw hm hz hK
  refine ⟨Q,hQsl,hQv,hQz,?_⟩
  exact actual_core_78_rank_of_third_projection_0203
    x2 z2 _ third hz2 hx2 hkill hLead

end RectangularH3.X2
#print axioms RectangularH3.X2.literal_short_core_rank_0203
