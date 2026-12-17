import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

/-! The actual unreserved exterior ordinary labels fill exactly the missing
places of the receiving slots (SPLIT_LADDER §4). No fresh labels are added. -/
namespace RectangularH3.Centered
open scoped BigOperators

theorem missing_slots_card110 {e k : ℕ} (load : Fin e → ℕ)
    (cap : ∀ h, load h ≤ k) :
    Fintype.card (Σ h : Fin e, Fin (k-load h)) = e*k - ∑ h, load h := by
  have h : (∑ j : Fin e, (k-load j)) + ∑ j : Fin e, load j = e*k := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _j : Fin e, k := by
        apply Finset.sum_congr rfl
        exact fun j _ => Nat.sub_add_cancel (cap j)
      _ = _ := by simp
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  omega

theorem allocate_exterior110 {e k r : ℕ} (load : Fin e → ℕ)
    (cap : ∀ h, load h ≤ k)
    (exterior : Finset (Fin r)) (avail : e*k ≤ (∑ h, load h) + exterior.card) :
    ∃ lab : (Σ h : Fin e, Fin (k-load h)) ↪ Fin r,
      ∀ j, lab j ∈ exterior := by
  classical
  let H := Σ h : Fin e, Fin (k-load h)
  have hs : Fintype.card H ≤ Fintype.card (↑exterior : Type) := by
    rw [Fintype.card_coe,show Fintype.card H = e*k - ∑ h, load h from missing_slots_card110 load cap]
    omega
  let map : H ↪ (↑exterior : Type) := (Fintype.equivFin H).toEmbedding.trans
    ((Fin.castLEEmb hs).trans (Fintype.equivFin (↑exterior : Type)).symm.toEmbedding)
  refine ⟨map.trans ⟨Subtype.val,Subtype.val_injective⟩,?_⟩
  intro j
  exact (map j).property

#print axioms missing_slots_card110
#print axioms allocate_exterior110
end RectangularH3.Centered
