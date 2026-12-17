import EarlyFixedMiddleSlots103
import EarlySlotThirdWitness102

/-! Local pure SECOND_GAP §1 fixed-middle construction for the ambient
receiving-row assembly. -/
namespace RectangularH3.EarlyTransport46
open Matrix
open scoped BigOperators
variable {r k e c : ℕ}

/-- Fix actual middle factors globally. In this one receiver, use untouched
head third factors and assign each exterior label only once. -/
theorem fixed_middle_exterior_receiver104
    (load : Fin e → ℕ) (cap : ∀ z, load z ≤ k)
    (outside reserved : Finset (Fin r)) (hsub : reserved ⊆ outside)
    (D : ℕ) (account : (∑ z, load z) = reserved.card + D) (demand : e*k ≤ outside.card + D)
    (part : ∀ z, Fin (load z) ↪ Fin r)
    (hpart : ∀ z j, part z j ∈ reserved)
    (Y : Matrix (Fin r) (Fin k) ℂ)
    (hY : ∀ l : Fin k ↪ Fin r, (∀ j, l j ∈ outside) → IsUnit (Y.submatrix l id))
    (Z₀ : Matrix (Fin r) (Fin c) ℂ)
    (G : Matrix (Fin c) (Fin e) ℂ) (L : Matrix (Fin e) (Fin c) ℂ) (hL : L * G = 1)
    (tag : ((Σ z : Fin e, Fin (k-load z)) ↪ Fin r) → Fin e × Fin k → Fin r)
    (ok : ∀ fill, (∀ j, fill j ∈ outside ∧ fill j ∉ reserved) →
      (∀ a p, tag fill a = tag fill p → a.1 = p.1) ∧
      (∀ a, tag fill a ∈ outside)) :
    ∃ (fill : (Σ z : Fin e, Fin (k-load z)) ↪ Fin r)
      (list : Fin e → Fin k ↪ Fin r) (Z : Matrix (Fin r) (Fin c) ℂ),
      (∀ j, fill j ∈ outside ∧ fill j ∉ reserved) ∧
      (∀ z j, list z ((finCongr (Nat.add_sub_of_le (cap z))) (Fin.castAdd (k-load z) j)) = part z j) ∧
      (∀ z j, list z ((finCongr (Nat.add_sub_of_le (cap z))) (Fin.natAdd (load z) j)) = fill ⟨z,j⟩) ∧
      (∀ z, Function.Surjective (fun u => vecMul u (Y.submatrix (list z) id))) ∧
      (∀ i, i ∉ outside → Z i = Z₀ i) ∧
      ∀ a j, (Z * G) (tag fill a) j = if j = a.1 then 1 else 0 := by
  obtain ⟨fill,list,hfill,hparts,hfills,hy⟩ :=
    fixed_middle_physical_slots103 load cap outside reserved hsub D account demand part hpart Y hY
  have ⟨aligned,exterior⟩ := ok fill hfill
  obtain ⟨Z,hkeep,haxis⟩ := frozen_actual_third_axes102 G L hL Z₀ (tag fill) aligned
  refine ⟨fill,list,Z,hfill,hparts,hfills,hy,?_,haxis⟩
  intro i hi
  apply hkeep i
  rintro ⟨a,rfl⟩
  exact hi (exterior a)

#print axioms fixed_middle_exterior_receiver104
end RectangularH3.EarlyTransport46
