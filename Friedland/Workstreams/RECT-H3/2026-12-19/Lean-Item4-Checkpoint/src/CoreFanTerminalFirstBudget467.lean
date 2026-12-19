import CoreFanTerminalFirstSlices466
import Mathlib.Data.Fintype.EquivFin

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
noncomputable section

/-- The exact terminal count `k (b−1) ≥ ab−r` provides distinct original
outside labels for every complement coordinate pair. -/
theorem terminal_first_budget467 {a b r k : ℕ} (hb : 1≤b) (hk : k≤a)
    (t : Fin k ↪ Fin r) (hCount : a*b≤r+k*(b-1)) :
    (a-k)*b≤r-k := by
  have hsr : k≤r := by simpa using Fintype.card_le_of_embedding t
  have hx : (a-k)*b+k*b=a*b := by rw [← Nat.add_mul,Nat.sub_add_cancel hk]
  have hy : k*(b-1)+k=k*b := by
    calc
      _ = k*(b-1)+k*1 := by rw [Nat.mul_one]
      _ = k*((b-1)+1) := (Nat.mul_add _ _ _).symm
      _ = k*b := by rw [Nat.sub_add_cancel hb]
  omega

theorem terminal_first_actual467 {a b c r k : ℕ} {σ : Type*}
    (inc : Arm293 a b c r ↪ σ) (t : Fin k ↪ Fin r)
    (hb : 1≤b) (hk : k≤a) (hCount : a*b≤r+k*(b-1)) :
    Generic (fun x : σ → ℂ =>
      ∀ z : Fin a × Fin b → ℂ,
        (∀ i, z ⬝ᵥ literalRadial302 (x ∘ inc) i=0) →
        (∀ j l, ∑ p : Fin a, (literalMarkOf294 (x ∘ inc)).x (t j) p * z (p,l)=0) →
        z=0) := by
  classical
  let F := Fin (a-k)
  let Out := {i : Fin r // i∉Set.range t}
  have hOut : Fintype.card Out=r-k := by
    change Fintype.card (↥(Set.range t)ᶜ)=r-k
    rw [Fintype.card_compl_set,Fintype.card_range,Fintype.card_fin,Fintype.card_fin]
  let axes : Fin k ⊕ F ≃ Fin a := Fintype.equivOfCardEq (by
    simp [F,Nat.add_comm k,Nat.sub_add_cancel hk])
  let out : (F × Fin b) ↪ Out := Nonempty.some (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod,hOut]
    simpa [F] using terminal_first_budget467 hb hk t hCount))
  let label : (Fin k ⊕ (F × Fin b)) ↪ Fin r :=
    { toFun := Sum.elim t (fun p => (out p).val)
      inj' := by
        intro p q h
        rcases p with p | p <;> rcases q with q | q
        · exact congrArg Sum.inl (t.injective h)
        · exact False.elim ((out q).property ⟨p,h⟩)
        · exact False.elim ((out p).property ⟨q,h.symm⟩)
        · exact congrArg Sum.inr (out.injective (Subtype.ext h)) }
  exact terminal_first_tests_generic466 inc axes label

#print axioms terminal_first_actual467
end
end RectangularH3.FortyEight.SmallWide
