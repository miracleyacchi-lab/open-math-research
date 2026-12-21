import X2ShortRetained0245
import X2PhysicalLeadingConsumption0203
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.X2
open TensorProduct LinearMap Module
open scoped BigOperators

universe uW
variable {k B C Q Q' T S W WP I J Z : Type*} [Field k]
variable {U UC : Type uW}

def secondaryOption0245 : Q' ⊕ S → Type _
  | .inl _ => Option U
  | .inr _ => Option UC

def secondaryStripeEquiv0245 :
    SecondaryMark0134 Q' S U UC ≃ Sigma (secondaryOption0245 (Q':=Q') (S:=S) (U:=U) (UC:=UC)) where
  toFun
    | .routineOrd q => ⟨.inl q,none⟩
    | .specialOrd s => ⟨.inr s,none⟩
    | .routineDiff q u => ⟨.inl q,some u⟩
    | .specialDiff s c => ⟨.inr s,some c⟩
  invFun
    | ⟨.inl q,none⟩ => .routineOrd q
    | ⟨.inr s,none⟩ => .specialOrd s
    | ⟨.inl q,some u⟩ => .routineDiff q u
    | ⟨.inr s,some c⟩ => .specialDiff s c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨a,b⟩; cases a <;> cases b <;> rfl

def secondaryThird0245 (D' : LiteralDonor0134 k C (Q' ⊕ S) I J) :
    Q' ⊕ S → J → k := D'.z ∘ Sum.inr

variable [Fintype C]

/-- Exactly the second factor of the ordinary or (77) difference column. -/
def secondarySecond0245 (D' : LiteralDonor0134 k C (Q' ⊕ S) I J)
    (s₀ : k) (v : U → C → k) (vc : UC → C → k) :
    ∀ j : Q' ⊕ S, secondaryOption0245 (U:=U) (UC:=UC) j → I → k
  | .inl q, none => D'.y (.inr (.inl q))
  | .inl _, some u => fun i =>
      -(∑ l, v u l * slopeDiagonal0113 (fun l => D'.slope (.inl l)) s₀ l * D'.y (.inl l) i)
  | .inr s, none => D'.y (.inr (.inr s))
  | .inr s, some c => fun i =>
      -(∑ l, vc c l * slopeDiagonal0113 (fun l => D'.slope (.inl l))
        (D'.slope (.inr (.inr s))) l * D'.y (.inl l) i)

theorem secondary_stripe_readback_0245 (D' : LiteralDonor0134 k C (Q' ⊕ S) I J)
    (s₀ : k) (v : U → C → k) (vc : UC → C → k) (l : SecondaryMark0134 Q' S U UC)
    (ij : I × J) :
    let e := secondaryStripeEquiv0245 l
    secondaryColumn0134 D' s₀ v vc l ij =
      secondarySecond0245 D' s₀ v vc e.1 e.2 ij.1 *
        secondaryThird0245 D' e.1 ij.2 := by
  cases l <;> rfl

variable [Fintype Q'] [Fintype S] [Fintype U] [Fintype UC] [Fintype J]
variable [DecidableEq J] [AddCommGroup Z] [Module k Z]
variable [Fintype B] [Fintype T] [Fintype W] [Fintype WP]

/-- Actual (78) H₀ with W′ and the real secondary bank, not an
independent auxiliary stripe space. All columns are in the same receiver. -/
theorem literal_H0_rank_of_physical_stripes_0245
    (D : LiteralDonor0134 k B (Q ⊕ T) I J) (D' : LiteralDonor0134 k C (Q' ⊕ S) I J)
    (w : W → B → k) (ws : WP → B → k) (s₀ : k) (v : U → C → k) (vc : UC → C → k)
    (third : (J → k) →ₗ[k] Z)
    (hz : LinearIndependent k (secondaryThird0245 D'))
    (hy : ∀ j, LinearIndependent k (secondarySecond0245 D' s₀ v vc j))
    (hkill : ∀ j, third (secondaryThird0245 D' j) = 0)
    (hLead : LinearIndependent k (TensorProduct.map
        (LinearMap.id : (I → k) →ₗ[k] (I → k)) third ∘
        actualReceiverEquiv0134.symm ∘ primaryColumn0134 D w ws)) :
    finrank k (Submodule.span k (Set.range (literalCoreColumn0134 D D' w ws s₀ v vc))) =
      Fintype.card (PrimaryMark0134 B T W WP) + Fintype.card (SecondaryMark0134 Q' S U UC) := by
  classical
  let L : Q' ⊕ S → Type _ := secondaryOption0245 (U:=U) (UC:=UC)
  let _ : ∀ a, Fintype (L a) := fun a => by
    rcases a with q|t
    · change Fintype (Option U)
      infer_instance
    · change Fintype (Option UC)
      infer_instance
  let σ : SecondaryMark0134 Q' S U UC ≃ Sigma L := secondaryStripeEquiv0245
  let p := primaryColumn0134 D w ws
  let x : ∀ a, L a → I → k := secondarySecond0245 D' s₀ v vc
  let z := secondaryThird0245 D'
  let G : Sigma L ⊕ PrimaryMark0134 B T W WP → I × J → k :=
    Sum.elim (fun v ij => x v.1 v.2 ij.1 * z v.1 ij.2) p
  let e : (PrimaryMark0134 B T W WP ⊕ SecondaryMark0134 Q' S U UC) ≃
      Sigma L ⊕ PrimaryMark0134 B T W WP :=
    (Equiv.sumComm _ _).trans (Equiv.sumCongr σ (Equiv.refl _))
  have hEq : G ∘ e = literalCoreColumn0134 D D' w ws s₀ v vc := by
    funext j ij
    cases j with
    | inl p => rfl
    | inr q => exact (secondary_stripe_readback_0245 D' s₀ v vc q ij).symm
  have hr : Set.range G = Set.range (literalCoreColumn0134 D D' w ws s₀ v vc) := by
    rw [← hEq, Set.range_comp, e.range_eq_univ, Set.image_univ]
  have hd : finrank k (Submodule.span k (Set.range G)) =
      Fintype.card (Sigma L) + Fintype.card (PrimaryMark0134 B T W WP) :=
    actual_core_78_rank_of_third_projection_0203 x z p third hz hy hkill hLead
  rw [hr, ← Fintype.card_congr σ, Nat.add_comm] at hd
  exact hd

end RectangularH3.X2
#print axioms RectangularH3.X2.secondary_stripe_readback_0245
#print axioms RectangularH3.X2.literal_H0_rank_of_physical_stripes_0245
