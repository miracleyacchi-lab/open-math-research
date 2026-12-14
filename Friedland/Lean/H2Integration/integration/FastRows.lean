import MiniBase

namespace Friedland.Word.Multiplication.Direct
open Matrix
variable {n : ℕ}

def accumulate (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => accumulate f i + f i

theorem accumulation (f : ℕ → ℕ) (k : ℕ) :
    accumulate f k = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp [accumulate]
  | succ k ih => rw [accumulate,ih,Finset.sum_range_succ]

def repeatWord (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => c+B*repeatWord c i

theorem repeated (c k : ℕ) : repeatWord c k = pack k (fun _ => c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeatWord,pack,ih]

theorem pack_zero (k : ℕ) : pack k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pack,ih,mul_zero,zero_add]

theorem pack_unit (c : ℕ) (i : Fin n) :
    pack n (fun j => if i=j then c else 0) = c*B^i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      have e (j : Fin k) : (0 : Fin (k+1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp [pack,e,pack_zero]
    | succ i =>
      simp only [pack,Fin.succ_ne_zero,if_false,Fin.succ_inj,Fin.val_succ,ih]
      ring

theorem neg_unit (i : Fin n) :
    bits (fun j => -(1 : M n) i j) = 1008*B^i.val := by
  rw [← pack_unit]
  unfold bits
  congr 1
  funext j
  by_cases h : i=j
  · subst j
    simp only [Matrix.one_apply_eq,if_true]
    decide
  · simp [h]

def sparseTerm (A : M n) (x : Fin n → ℕ) (i : Fin n) (k : ℕ) : ℕ :=
  if h : k<n then
    let a := (A i ⟨k,h⟩).val
    if a=0 then 0 else a * (x ⟨k,h⟩ &&& repeatWord 1023 n)
  else 0

def quick (A : M n) (x : Fin n → ℕ) (i : Fin n) : Bool :=
  let z := 1008*B^i.val + accumulate (sparseTerm A x i) n
  decide (z=1009*((z/1009) &&& repeatWord (2^29-1) n))

theorem quick_eq (A : M n) (x : Fin n → ℕ) (i : Fin n) : quick A x i = ok A x i := by
  have h : accumulate (sparseTerm A x i) n = ∑ k, (A i k).val * clip n (x k) := by
    rw [accumulation,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    simp only [sparseTerm,dif_pos k.isLt,clip,repeated]
    split
    · simp_all
    · rfl
  simp only [quick,ok,total,neg_unit,h,repeated,limit]
#print axioms quick_eq
end Friedland.Word.Multiplication.Direct
