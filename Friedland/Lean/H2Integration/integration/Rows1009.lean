import Product1009

namespace Friedland.Word.Multiplication.Direct
open Matrix
variable {n : ℕ}

/-- Keep ten bits from each 39-bit digit. Values above 1008 are allowed
in the witness. The conclusion is equality in ZMod 1009. -/
def clip (n x : ℕ) := x &&& pack n (fun _ => 1023)
def unpack (x : Fin n → ℕ) : M n := fun k j => (digit (clip n (x k)) j.val : F)
def total (A : M n) (x : Fin n → ℕ) (i : Fin n) (s : Finset (Fin n)) :=
  bits (fun j => -(1 : M n) i j) + ∑ k ∈ s, (A i k).val * clip n (x k)
def ok (A : M n) (x : Fin n → ℕ) (i : Fin n) : Bool :=
  let z := total A x i Finset.univ
  decide (z=1009*((z/1009) &&& limit n))

theorem clipped (x : ℕ) (j : Fin n) : digit (clip n x) j.val ≤ 1023 := by
  unfold clip
  rw [digit_and,digit_pack n (fun _ => 1023) (fun _ => by decide) j]
  exact Nat.and_le_right

theorem raw_row (A : M n) (x : Fin n → ℕ) (hn : n≤2048)
    (i : Fin n) (s : Finset (Fin n)) (j : Fin n) :
    digit (total A x i s) j.val ≤ 1008+s.card*(1008*1023) ∧
    (digit (total A x i s) j.val : F) =
      -(1 : M n) i j + ∑ k ∈ s, A i k*unpack x k j := by
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [total,Finset.sum_empty,add_zero,digits,Finset.card_empty,zero_mul,
      ZMod.natCast_zmod_val]
    exact ⟨bound _,trivial⟩
  | insert k s hk ih =>
    have e : total A x i (insert k s)=total A x i s+(A i k).val*clip n (x k) := by
      simp only [total,Finset.sum_insert hk]
      omega
    have h (l : Fin n) : digit (total A x i s) l.val+(A i k).val*digit (clip n (x k)) l.val
        ≤ 1008+(insert k s).card*(1008*1023) := by
      rw [Finset.card_insert_of_notMem hk]
      have h' := Nat.add_le_add (ih l).1 (Nat.mul_le_mul (bound (A i k)) (clipped (x k) l))
      omega
    have hh : ∀ l,l<n →
        digit (total A x i s) l+(A i k).val*digit (clip n (x k)) l < B := by
      intro l hl
      have u : (insert k s).card ≤ n := by simpa using Finset.card_le_univ (insert k s)
      refine lt_of_le_of_lt (h ⟨l,hl⟩) ?_
      unfold B
      omega
    rw [e,digit_ax _ _ _ n hh j.val j.isLt]
    refine ⟨h j,?_⟩
    rw [Nat.cast_add,(ih j).2,Nat.cast_mul,ZMod.natCast_zmod_val,Finset.sum_insert hk]
    unfold unpack
    ring

theorem verified (A : M n) (x : Fin n → ℕ) (hn : n≤2048)
    (h : ∀ i,ok A x i=true) : A*unpack x=1 := by
  ext i j
  have e := multiple n (total A x i Finset.univ) (of_decide_eq_true (h i)) j
  rw [(raw_row A x hn i Finset.univ j).2] at e
  rw [Matrix.mul_apply]
  exact neg_add_eq_zero.mp e |>.symm
#print axioms verified
end Friedland.Word.Multiplication.Direct
