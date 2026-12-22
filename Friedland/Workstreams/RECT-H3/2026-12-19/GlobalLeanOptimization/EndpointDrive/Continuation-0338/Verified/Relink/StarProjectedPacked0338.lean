import SparseTangentPacked2033

namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
open scoped BigOperators

private theorem pack_sum {ι} (s : Finset ι) (g : ι → ℕ → ℕ) (n : ℕ) :
    pack 8192 n (fun j => ∑ t ∈ s,g t j)=∑ t ∈ s,pack 8192 n (g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pack_const_zero]
  | @insert a s ha ih => simp only [Finset.sum_insert ha,pack_add,ih]

private theorem proj_wide_eq {a b c r n : ℕ} (X Y Z B W : Tree) (i : Fin a) (j : Fin b) (k : Fin c)
    (hW : ∀ p : Fin (r*(a+(b+c))), W.at p = pack 8192 n (entry B p)) :
    wide a b c r X Y Z W i j k=pack 8192 n (digit a b c r X Y Z B i j k) := by
  unfold wide digit
  rw [pack_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [arm,pack_add,pack_mul,hW]

private theorem proj_digit_bound {a b c r : ℕ} (hr : r≤24)
    (X Y Z B : Tree) (i : Fin a) (j : Fin b) (k : Fin c) (l : ℕ) :
    digit a b c r X Y Z B i j k l <8192 := by
  have hf (D : Tree) (t u : ℕ) : fx D t u≤4 := by unfold fx; omega
  have he (p : ℕ) : entry B p l≤7 := by unfold entry; omega
  suffices digit a b c r X Y Z B i j k l≤∑ _ : Fin r,(336 : ℕ) by simp at this;omega
  apply Finset.sum_le_sum
  intro t _
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul (hf Y t j) (hf Z t k)) (he (colId a b c r (t,.inl i)))
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul (hf X t i) (hf Z t k)) (he (colId a b c r (t,.inr (.inl j))))
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul (hf X t i) (hf Y t j)) (he (colId a b c r (t,.inr (.inr k))))
  dsimp only [arm]
  omega

/-- Row-restricted tangent certificates, with the authentic product read
from the actual tangent entries, not from a detached literal matrix. -/
def projCheck {a b c r n : ℕ} (row : Fin n → TensorIndex a b c)
    (X Y Z W Q : Tree) (u : Fin n) : Bool :=
  let q := row u
  wide a b c r X Y Z W q.1 q.2.1 q.2.2 == pack 8192 n (rhs Q u)

theorem proj_digit_mod {a b c r n : ℕ} (hr : r≤24)
    (row : Fin n → TensorIndex a b c) (X Y Z B W Q : Tree) (u l : Fin n)
    (hW : ∀ p : Fin (r*(a+(b+c))), W.at p = pack 8192 n (entry B p))
    (h : projCheck (r:=r) row X Y Z W Q u =true) :
    digit a b c r X Y Z B (row u).1 (row u).2.1 (row u).2.2 l % 5 =
      if u.val=l.val then 1 else 0 := by
  have hp := eq_of_beq h
  change wide a b c r X Y Z W (row u).1 (row u).2.1 (row u).2.2=pack 8192 n (rhs Q u) at hp
  rw [proj_wide_eq X Y Z B W _ _ _ hW] at hp
  have hh := pack_inj_bounded (by decide : 0<8192)
    (fun z _ => proj_digit_bound hr X Y Z B _ _ _ z)
    (fun z _ => show rhs Q u z <8192 by unfold rhs; split <;> omega)
    hp l l.isLt
  rw [hh]
  unfold rhs
  split <;> omega


#print axioms proj_digit_mod
end RectangularH3.StarBlocks0338
