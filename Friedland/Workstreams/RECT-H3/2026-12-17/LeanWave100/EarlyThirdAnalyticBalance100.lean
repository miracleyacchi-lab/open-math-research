import EarlyThirdBudgetIdentity100

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Literal integer derivative deficit from §3, retaining the Nat sizes of the
actual matrix, quotient and ordinary rows. -/
def thirdX100 {a : ℕ} (b c r : ℕ) (M : Fin a → ℕ) (g : Fin a) : ℤ :=
  (((b-M g)*(c-(M g+M ((finRotate a).symm g))) : ℕ) : ℤ) -
    (((r-M g-M ((finRotate a).symm g)) : ℕ) : ℤ)

theorem third_pair_le_total100 {a : ℕ} (M : Fin a → ℕ) (g : Fin a)
    (hne : (finRotate a).symm g ≠ g) :
    M g+M ((finRotate a).symm g) ≤ ∑ i, M i := by
  classical
  have hh : ∀ i ∈ ({g,(finRotate a).symm g} : Finset (Fin a)), i ∈ Finset.univ := by simp
  have hl := Finset.sum_le_sum_of_subset (f := M) hh
  rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using Ne.symm hne),
    Finset.sum_singleton] at hl
  exact hl

theorem third_actual_budget_identity100 {a b c r σ : ℕ} (M : Fin a → ℕ)
    (hR : ∑ g,M g = r)
    (hσ : (σ : ℤ) = (r : ℤ)*((a : ℤ)+b+c-2)-(a : ℤ)*b*c)
    (hm : ∀ g, M g ≤ b)
    (hfull : ∀ g, b ≤ M g+M (finRotate a g))
    (hc : ∀ g, M g+M ((finRotate a).symm g) ≤ c)
    (hr : ∀ g, M g+M ((finRotate a).symm g) ≤ r) :
    (∑ g, thirdX100 b c r M g)+(σ : ℤ) =
    (↑(∑ g, (M g+M (finRotate a g)-b)*M g) : ℤ) := by
  rw [hσ]
  have hR' : (∑ g, (M g : ℤ)) = (r : ℤ) := by exact_mod_cast hR
  have HH := third_signed_budget_identity100 (b : ℤ) (c : ℤ) (r : ℤ)
    (fun g => (M g : ℤ)) (finRotate a) hR'
  have hw (g : Fin a) : (↑(M g+M (finRotate a g)-b) : ℤ) =
      (M g : ℤ)+M (finRotate a g)-b := by
    rw [Nat.cast_sub (hfull g),Nat.cast_add]
  simp only [Nat.cast_sum,Nat.cast_mul]
  simp_rw [hw]
  have hx (g : Fin a) : thirdX100 b c r M g =
      ((b:ℤ)-M g)*((c:ℤ)-(M g+M ((finRotate a).symm g)))-
        ((r:ℤ)-M g-M ((finRotate a).symm g)) := by
    unfold thirdX100
    have hr' := hr g
    rw [Nat.cast_mul,Nat.cast_sub (hm g),Nat.cast_sub (hc g),Nat.cast_add,
      Nat.cast_sub (by omega : M ((finRotate a).symm g) ≤ r-M g),
      Nat.cast_sub (by omega : M g ≤ r)]
  simp_rw [hx]
  exact HH

#print axioms third_pair_le_total100
#print axioms third_actual_budget_identity100
end RectangularH3.EarlyTransport46
