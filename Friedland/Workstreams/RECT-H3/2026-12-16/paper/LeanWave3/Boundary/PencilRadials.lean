import PencilTest
import NodalWitness

/-! The pencil quotient is the annihilator of a list of bona fide
rank-one pair products. Its radial vanishing equations are solved explicitly. -/
namespace RectangularH3.Packing
open Nodal
noncomputable section

variable {n q : ℕ}

abbrev Aux (n q : ℕ) := (Fin (q+1) × Option (Fin n)) ⊕ Fin q

def lastRows (i : Fin n) : Fin (n+3) := ⟨i.val+3,by omega⟩

def pencilX (p : Aux n q) (i : Fin (n+3)) : ℂ := match p with
  | .inl (j,none) => atom 1 i - lamP j * atom 0 i
  | .inl (_,some l) => atom (lastRows l) i
  | .inr _ => atom 2 i

def pencilY (p : Aux n q) (j : Fin (q+1)) : ℂ := match p with
  | .inl (k,_) => atom k j
  | .inr k => atom k.succ j - atom 0 j

def PencilRadials (H : Fin (q+1) → Fin (n+3) → ℂ) : Prop :=
  ∀ p : Aux n q, ∑ j, pencilY p j * (∑ i, pencilX p i * H j i) = 0

theorem row_one {H : Fin (q+1) → Fin (n+3) → ℂ} (h : PencilRadials H)
    (j : Fin (q+1)) : H j 1 = lamP j * H j 0 := by
  have he := h (.inl (j,none))
  apply sub_eq_zero.mp
  simpa [pencilX,pencilY,atom,sub_mul,Finset.sum_sub_distrib,ite_mul] using he

theorem row_two {H : Fin (q+1) → Fin (n+3) → ℂ} (h : PencilRadials H)
    (j : Fin (q+1)) : H j 2 = H 0 2 := by
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    have he := h (.inr j)
    apply sub_eq_zero.mp
    simpa [pencilX,pencilY,atom,sub_mul,Finset.sum_sub_distrib,ite_mul] using he

theorem row_last {H : Fin (q+1) → Fin (n+3) → ℂ} (h : PencilRadials H)
    (j : Fin (q+1)) (i : Fin n) : H j (lastRows i) = 0 := by
  have he := h (.inl (j,some i))
  simpa [pencilX,pencilY,atom,ite_mul] using he

theorem contract_pencil {H : Fin (q+1) → Fin (n+3) → ℂ} (h : PencilRadials H)
    (x : Fin (n+3) → ℂ) (j : Fin (q+1)) :
    ∑ i, x i * H j i = (x 0+lamP j*x 1)*H j 0 + x 2*H 0 2 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have hh (i : Fin n) : i.succ.succ.succ = lastRows i := by ext; simp [lastRows]
  have hv (j : Fin (q+1)) :
      (Fin.succ (0 : Fin (n+2)) = (1 : Fin (n+3))) ∧
      ((Fin.succ (0 : Fin (n+1))).succ = (2 : Fin (n+3))) := by
    constructor
    · rfl
    · rfl
  simp only [(hv j).1,(hv j).2,hh,row_last h,mul_zero,Finset.sum_const_zero,add_zero,
    row_one h,row_two h]
  ring

theorem pencil_ext {H : Fin (q+1) → Fin (n+3) → ℂ}
    (h : PencilRadials H) (hU : ∀ j, H j 0 = 0) (hS : H 0 2 = 0) : H = 0 := by
  funext j i
  change H j i = 0
  by_cases hi : 3 ≤ i.val
  · let k : Fin n := ⟨i.val-3,by omega⟩
    have hk : lastRows k = i := by ext; simp [lastRows,k]; omega
    rw [← hk,row_last h]
  · have he : i = 0 ∨ i = 1 ∨ i = 2 := by
      have ht : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases ht with h0|h1|h2
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext h2))
    rcases he with h0|h1|h2
    · exact h0 ▸ hU j
    · rw [h1,row_one h,hU,mul_zero]
    · rw [h2,row_two h,hS]

end
#print axioms contract_pencil
#print axioms pencil_ext
end RectangularH3.Packing
