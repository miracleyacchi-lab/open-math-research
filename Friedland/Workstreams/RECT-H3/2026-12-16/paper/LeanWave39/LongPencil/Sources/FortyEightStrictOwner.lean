import FortyEightOwnerBalance
import PlateauEndpoint

/-!
Balanced column selection for the literal H3 expected number of labels.
No disjoint placement, auxiliary owner-rank assumption, or general-position
hypothesis is left on the input. This is the local product-rank step only.
-/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r E : ℕ}

def BalancedProperty (K : Type*) [Field K] (a b E r : ℕ) : Prop :=
  ∃ e : OwnerLabels (count a b E) ≃ Fin r,
    Contact.Generic (fun x : Fin r × Fin a → K =>
      LinearIndependent K (fun t : Fin r => fun k : Fin a × Fin b =>
        x (t,k.1) * (if k.2 = (e.symm t).1 then 1 else 0)) ∧
      (∀ i, finrank K (ownerPlane (actualOwners (count a b E) e.toEmbedding x i)) =
        quota b E i) ∧
      ∀ n : ℕ, ∀ t : Fin (n+1) ↪ Fin b,
        ProductBound (E/b) (fun i => ownerPlane (actualOwners (count a b E) e.toEmbedding x (t i))))

theorem balanced_property (K : Type*) [Field K] [Infinite K]
    (hb : 0 < b) (hr : 0 < r) (hE : E+r = a*b) : BalancedProperty K a b E r := by
  let p := count a b E
  let e : OwnerLabels p ≃ Fin r := Fintype.equivOfCardEq (count_card hb hr hE)
  have hlt : E < a*b := by omega
  have hp : ∀ i, p i + E/b ≤ a := count_bound hb hlt
  refine ⟨e,?_⟩
  apply (generic_labels K p e.toEmbedding hp).mono
  rintro x ⟨hx,hy⟩
  refine ⟨?_,?_,hy⟩
  · have hi := radial_independent p e.toEmbedding x
      (fun i => (Nat.le_add_right _ _).trans (hp i)) hx
    have hre := hi.comp e.symm e.symm.injective
    have he : radial p e.toEmbedding x ∘ e.symm =
        (fun t : Fin r => fun k : Fin a × Fin b =>
          x (t,k.1) * (if k.2 = (e.symm t).1 then 1 else 0)) := by
      funext t k
      simp only [Function.comp_apply,radial,Equiv.toEmbedding_apply,Equiv.apply_symm_apply]
    rw [he] at hre
    exact hre
  · intro i
    rw [hx i]
    exact Nat.sub_sub_self (quota_bound hb hlt i)

theorem strict_owner_products (K : Type*) [Field K] [Infinite K] (hs : Strict a b c) :
    BalancedProperty K a b (deficit a b c) (expected a b c) := by
  have hr := expected_pos_lt_product hs
  have ha := hs.first
  have hb := hs.ordered₁
  exact balanced_property K (by omega) hr.1 (Nat.sub_add_cancel hr.2.le)

#print axioms balanced_property
#print axioms strict_owner_products
end
end RectangularH3.FortyEight
