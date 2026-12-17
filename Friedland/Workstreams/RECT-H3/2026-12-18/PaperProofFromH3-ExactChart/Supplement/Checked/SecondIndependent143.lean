import SecondPath142
namespace RectangularH3.Second
open scoped BigOperators
def sliceSum {a b c p : ℕ} (s : Finset (Fin c)) (S : Fin c → Fin a → Fin b → ZMod p) :
    Fin a → Fin b → ZMod p := fun i j => ∑ k ∈ s, S k i j
theorem grid_of_independent_path_blocks143 {a b c r p n f L d : ℕ} [Fact p.Prime]
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p)
    (hlen : c+n ≤ r)
    (owner : Fin c → Fin n)
    (hsupport : ∀ k j, (k.val*f < (j.val+1)*L ∧ j.val*L < (k.val+1)*f) ↔ owner k = j)
    (K : Fin c → (Fin d → ZMod p) → Fin a → Fin b → ZMod p)
    (hK : ∀ k S,
      (∀ t, (∑ i : Fin a, ∑ j : Fin b, x t i * y t j * S i j) = 0) →
      (∀ i, (∑ j : Fin b, y (Fin.castLE (by omega : c ≤ r) k) j * S i j) = 0) →
      (∀ j, (∑ i : Fin a, x (Fin.castLE (by omega : c ≤ r) k) i * S i j) = 0) →
      ∃ u, K k u = S)
    (hK0 : ∀ (k : Fin c) i j, K k 0 i j = 0)
    (blocks : ∀ (j : Fin n) (u : Fin c → Fin d → ZMod p),
      (∀ i, (∑ v : Fin b, y ⟨c+j, by have := j.isLt; omega⟩ v *
        sliceSum (Finset.univ.filter (fun k => owner k = j)) (fun k => K k (u k)) i v) = 0) →
      (∀ v, (∑ i : Fin a, x ⟨c+j, by have := j.isLt; omega⟩ i *
        sliceSum (Finset.univ.filter (fun k => owner k = j)) (fun k => K k (u k)) i v) = 0) →
      ∀ k, owner k = j → u k = 0) : GridSpan a b c r := by
  apply grid_of_path_checks x y hlen (n := n) (f := f) (L := L)
  intro S hrad hl hr hbl hbr k i v
  choose u hu using fun k => hK k (S k) (fun t => hrad t k) (hl k) (hr k)
  have hk : u k = 0 := by
    apply blocks (owner k) u _ _ k rfl
    · intro i
      simpa only [sliceSum, Finset.sum_filter, hu, hsupport] using hbl (owner k) i
    · intro v
      simpa only [sliceSum, Finset.sum_filter, hu, hsupport] using hbr (owner k) v
  rw [← hu k, hk, hK0]
#print axioms grid_of_independent_path_blocks143
end RectangularH3.Second
