import ResearchVerification.Friedland.RectH2.PathPencil

/-! Paper §4, actual finite pair block. This connects the preceding
padded anti-diagonal proof with the literal sum of the two products. -/
namespace ResearchVerification.Friedland.RectH2.CanonicalMatrix

open scoped BigOperators
open PathPencil

abbrev In (l s : ℕ) := Fin (l+1) × Fin s
abbrev Out (l s : ℕ) := Fin l × Fin (s+1)

def pad (l s : ℕ) (x : In l s → ℂ) (i j : ℕ) : ℂ :=
  if hi : i < l+1 then
    if hj : j < s then x (⟨i,hi⟩,⟨j,hj⟩) else 0
  else 0

theorem pad_supported (l s : ℕ) (x : In l s → ℂ) :
    Supported l s (pad l s x) := by
  intro i j h
  rcases h with h | h
  · have hi : ¬ i < l+1 := by omega
    simp [pad,hi]
  · simp [pad,not_lt.mpr h]

theorem pad_at (l s : ℕ) (x : In l s → ℂ) (q : In l s) :
    pad l s x q.1.val q.2.val=x q := by
  rcases q with ⟨i,j⟩
  simp [pad,i.isLt,j.isLt]

/-- A sum of the two actual coordinate projection/insertion products.
The second summand is literally the shift (i+1,j-1). -/
def pair (l s : ℕ) : Matrix (Out l s) (In l s) ℂ :=
  fun u v =>
    (if v.1.val=u.1.val ∧ v.2.val=u.2.val then 1 else 0) +
    (if v.1.val=u.1.val+1 ∧ u.2.val=v.2.val+1 then 1 else 0)

/-- The finite coordinate selector, also valid for an empty dimension
or an out-of-range requested coordinate. -/
theorem select_sum (l s i j : ℕ) (x : In l s → ℂ) :
    (∑ q : In l s, if q.1.val=i ∧ q.2.val=j then x q else 0)=pad l s x i j := by
  classical
  by_cases hi : i < l+1
  · by_cases hj : j < s
    · let q₀ : In l s := (⟨i,hi⟩,⟨j,hj⟩)
      rw [Finset.sum_eq_single q₀]
      · simp [q₀,pad,hi,hj]
      · intro q _ hq
        have hne : ¬(q.1.val=i ∧ q.2.val=j) := by
          intro h
          apply hq
          exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
        simp [hne]
      · simp
    · rw [show pad l s x i j=0 by simp [pad,hi,hj]]
      apply Finset.sum_eq_zero
      intro q _
      have hne : q.2.val ≠ j := by
        intro h
        apply hj
        rw [← h]
        exact q.2.isLt
      simp [hne]
  · rw [show pad l s x i j=0 by simp [pad,hi]]
    apply Finset.sum_eq_zero
    intro q _
    have hne : q.1.val ≠ i := by
      intro h
      apply hi
      rw [← h]
      exact q.1.isLt
    simp [hne]

theorem action (l s : ℕ) (x : In l s → ℂ) (u : Out l s) :
    (pair l s).mulVec x u=pad l s x u.1.val u.2.val+
      (if u.2.val=0 then 0 else pad l s x (u.1.val+1) (u.2.val-1)) := by
  classical
  change (∑ q : In l s, ((if q.1.val=u.1.val ∧ q.2.val=u.2.val then 1 else 0)+
    (if q.1.val=u.1.val+1 ∧ u.2.val=q.2.val+1 then 1 else 0))*x q)=_
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul]
  rw [select_sum]
  by_cases hj : u.2.val=0
  · rw [if_pos hj]
    congr 1
    apply Finset.sum_eq_zero
    intro q _
    have hn : u.2.val ≠ q.2.val+1 := by omega
    simp [hn]
  · rw [if_neg hj]
    congr 1
    calc
      _ = ∑ q : In l s, if q.1.val=u.1.val+1 ∧ q.2.val=u.2.val-1 then x q else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        have he : (u.2.val=q.2.val+1) ↔ (q.2.val=u.2.val-1) := by omega
        simp only [he]
      _ = _ := select_sum l s _ _ x

theorem kernel_iff (l s : ℕ) (x : In l s → ℂ) :
    (pair l s).mulVec x=0 ↔ PairKernel l s (pad l s x) := by
  constructor
  · intro h i hi j hj
    have H := congrFun h (⟨i,hi⟩,⟨j,by omega⟩)
    rw [action] at H
    exact H
  · intro h
    funext u
    rw [action]
    exact h u.1.val u.1.isLt u.2.val (by have H := u.2.isLt; omega)

/-- The actual transpose is the same two-product pair after swapping
path lengths and the tensor indices. This is why the cokernel has
the opposite free anti-diagonal interval. -/
theorem transpose_entry (l s : ℕ) (u : Out l s) (v : In l s) :
    pair l s u v = pair s l (v.2,v.1) (u.2,u.1) := by
  have h₁ : (v.1.val=u.1.val ∧ v.2.val=u.2.val) ↔
      (u.2.val=v.2.val ∧ u.1.val=v.1.val) := by
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₂.symm,h₁.symm⟩
  have h₂ : (v.1.val=u.1.val+1 ∧ u.2.val=v.2.val+1) ↔
      (u.2.val=v.2.val+1 ∧ v.1.val=u.1.val+1) := and_comm
  change ((if v.1.val=u.1.val ∧ v.2.val=u.2.val then (1:ℂ) else 0) +
      (if v.1.val=u.1.val+1 ∧ u.2.val=v.2.val+1 then 1 else 0)) =
    ((if u.2.val=v.2.val ∧ u.1.val=v.1.val then 1 else 0) +
      (if u.2.val=v.2.val+1 ∧ v.1.val=u.1.val+1 then 1 else 0))
  simp only [h₁,h₂]

/-- Every actual finite kernel vector has the original anti-diagonal
parameterization, without postulating its rank. -/
theorem actual_kernel_parameters (l s : ℕ) (x : In l s → ℂ)
    (h : (pair l s).mulVec x=0) :
    ∃ z : Fin (s-l) → ℂ, ∀ i j, pad l s x i j=lift l s z i j := by
  obtain ⟨z,hz⟩ := exists_lift (pad_supported l s x) ((kernel_iff l s x).mp h)
  refine ⟨z,?_⟩
  intro i j
  exact (congrFun (congrFun hz i) j).symm

#print axioms select_sum
#print axioms action
#print axioms kernel_iff
#print axioms transpose_entry
#print axioms actual_kernel_parameters
end ResearchVerification.Friedland.RectH2.CanonicalMatrix
