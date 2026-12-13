import Digits
namespace Friedland.Word
open scoped BigOperators

def wide (s : ℕ) : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f 0+B^s*wide s n (fun i => f i.succ)

theorem wide_sum (s n : ℕ) (f : Fin n → ℕ) :
    wide s n f=∑ i,f i*B^(s*i.val) := by
  induction n with
  | zero => simp [wide]
  | succ n ih =>
    rw [wide,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,mul_zero,pow_zero,mul_one,Finset.mul_sum,Fin.val_succ,
      Nat.mul_succ,pow_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

theorem pack_sum (n : ℕ) (f : Fin n → ℕ) : pack n f=∑ i,f i*B^i.val := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Finset.mul_sum,Fin.val_succ,pow_succ]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

variable {a b c : ℕ}
def join (f : Fin a → ℕ) (g : Fin b → ℕ) (i : Fin (a*b)) :=
  f (finProdFinEquiv.symm i).1*g (finProdFinEquiv.symm i).2

theorem join_pack (f : Fin a → ℕ) (g : Fin b → ℕ) :
    wide b a f*pack b g=pack (a*b) (join f g) := by
  rw [wide_sum,pack_sum,pack_sum,← (finProdFinEquiv (m:=a) (n:=b)).sum_comp,
    Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [join,Equiv.symm_apply_apply]
  change _ = f i*g j*B^(j.val+b*i.val)
  rw [pow_add]
  ring

def nat (x : ℤ) : ℕ := (x%8191).toNat
theorem nat_lt (x : ℤ) : nat x<8192 := by unfold nat;omega
theorem nat_cast (x : ℤ) : (nat x:K)=(x:K) := by
  unfold nat
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  exact ZMod.intCast_mod x 8191

def tensor (f : Fin a → ℤ) (g : Fin b → ℤ) (h : Fin c → ℤ) :=
  wide (b*c) a (nat ∘ f)*(wide c b (nat ∘ g)*pack c (nat ∘ h))

theorem tensor_entry (f : Fin a → ℤ) (g : Fin b → ℤ) (h : Fin c → ℤ)
    (i : Fin a) (j : Fin b) (k : Fin c) :
    (digit (tensor f g h) (finProdFinEquiv (i,finProdFinEquiv (j,k))).val:K)=
      ((f i*g j*h k:ℤ):K) := by
  unfold tensor
  rw [join_pack,join_pack]
  have bd (q : Fin (a*(b*c))) : join (nat ∘ f) (join (nat ∘ g) (nat ∘ h)) q<B := by
    simp only [join,Function.comp_apply]
    change _ < 8192*(8192*8192)
    exact Nat.mul_lt_mul_of_lt_of_lt (nat_lt _) (Nat.mul_lt_mul_of_lt_of_lt (nat_lt _) (nat_lt _))
  rw [digit_pack _ _ bd]
  simp only [join,Equiv.symm_apply_apply,Function.comp_apply,Nat.cast_mul,nat_cast,Int.cast_mul,mul_assoc]
end Friedland.Word
