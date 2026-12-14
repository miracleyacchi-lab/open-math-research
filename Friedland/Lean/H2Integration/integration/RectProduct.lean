import FastRows
namespace Friedland.Word.Multiplication.RectProduct
open Matrix Direct
variable {K : Type} [Fintype K] {n : ℕ}

def total (A : K → F) (x : K → ℕ) (y : Fin n → F) (s : Finset K) :=
  bits (fun j => -y j) + ∑ k ∈ s, (A k).val * clip n (x k)
theorem raw_row (A : K → F) (x : K → ℕ) (hn : Fintype.card K≤2048)
    (y : Fin n → F) (s : Finset K) (j : Fin n) :
    digit (total A x y s) j.val ≤ 1008+s.card*(1008*1023) ∧
    (digit (total A x y s) j.val : F) =
      -y j + ∑ k ∈ s, A k*(digit (clip n (x k)) j.val : F) := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [total,Finset.sum_empty,add_zero,digits,Finset.card_empty,zero_mul,
      ZMod.natCast_zmod_val]
    exact ⟨bound _,trivial⟩
  | insert k s hk ih =>
    have e : total A x y (insert k s)=total A x y s+(A k).val*clip n (x k) := by
      simp only [total,Finset.sum_insert hk]
      omega
    have h (l : Fin n) : digit (total A x y s) l.val+(A k).val*digit (clip n (x k)) l.val
        ≤ 1008+(insert k s).card*(1008*1023) := by
      rw [Finset.card_insert_of_notMem hk]
      have h' := Nat.add_le_add (ih l).1 (Nat.mul_le_mul (bound (A k)) (clipped (x k) l))
      omega
    have hh : ∀ l,l<n →
        digit (total A x y s) l+(A k).val*digit (clip n (x k)) l < B := by
      intro l hl
      have u : (insert k s).card ≤ Fintype.card K := by simpa using Finset.card_le_univ (insert k s)
      refine lt_of_le_of_lt (h ⟨l,hl⟩) ?_
      unfold B
      omega
    rw [e,digit_ax _ _ _ n hh j.val j.isLt]
    refine ⟨h j,?_⟩
    rw [Nat.cast_add,(ih j).2,Nat.cast_mul,ZMod.natCast_zmod_val,Finset.sum_insert hk]
    ring



def unpacked {L : Type} (n : ℕ) (x : L → ℕ) : Matrix L (Fin n) F :=
  fun k j => (digit (clip n (x k)) j.val : F)

def check (a : K → F) (v : K → ℕ) (y : Fin n → F) :=
  let z := total a v y Finset.univ
  decide (z=1009*((z/1009) &&& limit n))

theorem product {L : Type} (A : Matrix L K F) (v : K → ℕ) (Y : Matrix L (Fin n) F)
    (hn : Fintype.card K ≤ 2048) (h : ∀ i,check (A i) v (Y i)=true) :
    A * unpacked n v=Y := by
  ext i j
  have e := multiple n (total (A i) v (Y i) Finset.univ) (of_decide_eq_true (h i)) j
  rw [(raw_row (A i) v hn (Y i) Finset.univ j).2] at e
  rw [Matrix.mul_apply]
  exact neg_add_eq_zero.mp e |>.symm

theorem left_product {L : Type} (A : Matrix K L F) (v : K → ℕ) (Y : Matrix (Fin n) L F)
    (hn : Fintype.card K ≤ 2048) (h : ∀ i,check (A.transpose i) v (Y.transpose i)=true) :
    (unpacked n v).transpose * A=Y := by
  apply Matrix.transpose_injective
  rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  exact product _ _ _ hn h
#print axioms left_product
end Friedland.Word.Multiplication.RectProduct
