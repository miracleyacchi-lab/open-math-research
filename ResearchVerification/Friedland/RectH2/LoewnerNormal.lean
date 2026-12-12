import ResearchVerification.Friedland.RectH2.PartialTangent

/-! RECT-H2, pinned paper 206ad431 §3.1 and canonical paper §5:
the actual conormal equations and the scalar Loewner identity.
No projected matrix is assumed to have independent entries. -/
namespace ResearchVerification.Friedland.RectH2.LoewnerNormal

open scoped BigOperators
open PartialTangent
variable {I J K R : Type}
variable [Fintype I] [Fintype J] [Fintype K]

def first (y : R → J → ℂ) (z : R → K → ℂ)
    (F : I × J × K → ℂ) (a : R) (i : I) : ℂ :=
  ∑ j, ∑ k, (y a j*z a k)*F (i,j,k)

def second (x : R → I → ℂ) (z : R → K → ℂ)
    (F : I × J × K → ℂ) (a : R) (j : J) : ℂ :=
  ∑ i, ∑ k, (x a i*z a k)*F (i,j,k)

def third (x : R → I → ℂ) (y : R → J → ℂ)
    (F : I × J × K → ℂ) (a : R) (k : K) : ℂ :=
  ∑ i, ∑ j, (x a i*y a j)*F (i,j,k)

section Matrix
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem first_action (own : R → Bool) (x : R → I → ℂ)
    (y : R → J → ℂ) (z : R → K → ℂ) (F : I × J × K → ℂ)
    (a : R) (i : I) :
    (matrix own x y z).transpose.mulVec F (a,.inl i) =
      if own a = true then first y z F a i else 0 := by
  classical
  by_cases h : own a = true
  · rw [if_pos h]
    change (∑ p : I × J × K, matrix own x y z p (a,.inl i)*F p)=_
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp [matrix,h,first]
    · intro i' _ hn
      simp [matrix,Ne.symm hn]
    · simp
  · rw [if_neg h]
    simp [Matrix.mulVec,dotProduct,matrix,h]

theorem second_action (own : R → Bool) (x : R → I → ℂ)
    (y : R → J → ℂ) (z : R → K → ℂ) (F : I × J × K → ℂ)
    (a : R) (j : J) :
    (matrix own x y z).transpose.mulVec F (a,.inr (.inl j)) =
      if own a = true then second x z F a j else 0 := by
  classical
  by_cases h : own a = true
  · rw [if_pos h]
    change (∑ p : I × J × K, matrix own x y z p (a,.inr (.inl j))*F p)=_
    simp only [Fintype.sum_prod_type,second]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single j]
    · simp [matrix,h]
    · intro j' _ hn
      simp [matrix,Ne.symm hn]
    · simp
  · rw [if_neg h]
    simp [Matrix.mulVec,dotProduct,matrix,h]

theorem third_action (own : R → Bool) (x : R → I → ℂ)
    (y : R → J → ℂ) (z : R → K → ℂ) (F : I × J × K → ℂ)
    (a : R) (k : K) :
    (matrix own x y z).transpose.mulVec F (a,.inr (.inr k)) =
      third x y F a k := by
  classical
  change (∑ p : I × J × K, matrix own x y z p (a,.inr (.inr k))*F p)=_
  simp only [Fintype.sum_prod_type,third]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single k]
  · simp [matrix]
  · intro k' _ hn
    simp [matrix,Ne.symm hn]
  · simp

/-- Every equation is a genuine tangent column. In particular the
unowned labels carry the third arm, not the other two arms. -/
theorem conormal_iff (own : R → Bool) (x : R → I → ℂ)
    (y : R → J → ℂ) (z : R → K → ℂ) (F : I × J × K → ℂ) :
    (matrix own x y z).transpose.mulVec F = 0 ↔
      (∀ a, own a = true → ∀ i, first y z F a i = 0) ∧
      (∀ a, own a = true → ∀ j, second x z F a j = 0) ∧
      (∀ a k, third x y F a k = 0) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro a ha i
      have H := congrFun h (a,.inl i)
      rw [first_action,if_pos ha] at H
      exact H
    · intro a ha j
      have H := congrFun h (a,.inr (.inl j))
      rw [second_action,if_pos ha] at H
      exact H
    · intro a k
      have H := congrFun h (a,.inr (.inr k))
      rw [third_action] at H
      exact H
  · rintro ⟨hf,hs,ht⟩
    funext q
    rcases q with ⟨a,i|j|k⟩
    · rw [first_action]
      by_cases ha : own a = true
      · rw [if_pos ha,hf a ha i]
        rfl
      · rw [if_neg ha]
        rfl
    · rw [second_action]
      by_cases ha : own a = true
      · rw [if_pos ha,hs a ha j]
        rfl
      · rw [if_neg ha]
        rfl
    · rw [third_action,ht a k]
      rfl
end Matrix

/-- Actual evaluation of a conormal slice by the second and third
factor tuples, i.e. the entries of Y F_i Z^T in the paper. -/
def slice (y : R → J → ℂ) (z : R → K → ℂ)
    (F : I × J × K → ℂ) (a b : R) (i : I) : ℂ :=
  ∑ j, ∑ k, (y a j*z b k)*F (i,j,k)

omit [Fintype I] in
theorem slice_diagonal (y : R → J → ℂ) (z : R → K → ℂ)
    (F : I × J × K → ℂ) (a : R) (i : I) :
    slice y z F a a i = first y z F a i := rfl

/-- The radial equations impose the first node's affine relation on
every evaluated slice, including pairs with an unowned left label. -/
theorem left_label (x : R → I → ℂ) (y : R → J → ℂ)
    (z : R → K → ℂ) (F : I × J × K → ℂ) (a b : R)
    (h : ∀ k, third x y F a k=0) :
    ∑ i, x a i*slice y z F a b i = 0 := by
  calc
    _ = ∑ i, ∑ j, ∑ k, z b k*((x a i*y a j)*F (i,j,k)) := by
      simp only [slice,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ i, ∑ k, ∑ j, z b k*((x a i*y a j)*F (i,j,k)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ j, z b k*((x a i*y a j)*F (i,j,k)) := by
      rw [Finset.sum_comm]
    _ = ∑ k, z b k*third x y F a k := by
      simp only [third,Finset.mul_sum]
    _ = 0 := by simp [h]

/-- The full owner's second arm supplies the second node's relation. -/
theorem right_label (x : R → I → ℂ) (y : R → J → ℂ)
    (z : R → K → ℂ) (F : I × J × K → ℂ) (a b : R)
    (h : ∀ j, second x z F b j=0) :
    ∑ i, x b i*slice y z F a b i = 0 := by
  calc
    _ = ∑ i, ∑ j, ∑ k, y a j*((x b i*z b k)*F (i,j,k)) := by
      simp only [slice,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ j, ∑ i, ∑ k, y a j*((x b i*z b k)*F (i,j,k)) := by
      rw [Finset.sum_comm]
    _ = ∑ j, y a j*second x z F b j := by
      simp only [second,Finset.mul_sum]
    _ = 0 := by simp [h]

def conic (t f : R → ℂ) (a : R) : Fin 3 → ℂ := ![1,t a,f a]

theorem conic_left (t f : R → ℂ) (y : R → J → ℂ)
    (z : R → K → ℂ) (F : Fin 3 × J × K → ℂ) (a b : R)
    (h : ∀ k, third (conic t f) y F a k=0) :
    slice y z F a b 0 + t a*slice y z F a b 1 +
      f a*slice y z F a b 2=0 := by
  simpa [conic,Fin.sum_univ_three,add_assoc] using left_label (conic t f) y z F a b h

theorem conic_right (t f : R → ℂ) (y : R → J → ℂ)
    (z : R → K → ℂ) (F : Fin 3 × J × K → ℂ) (a b : R)
    (h : ∀ j, second (conic t f) z F b j=0) :
    slice y z F a b 0 + t b*slice y z F a b 1 +
      f b*slice y z F a b 2=0 := by
  simpa [conic,Fin.sum_univ_three,add_assoc] using right_label (conic t f) y z F a b h

/-- Off the shared diagonal, subtract the two actual constraints.
The diagonal is handled separately by the full owner's first arm. -/
theorem loewner_offdiag (x y fx fy m₀ m₁ m₂ : ℂ)
    (hne : x ≠ y)
    (h₁ : m₀+x*m₁+fx*m₂=0)
    (h₂ : m₀+y*m₁+fy*m₂=0) :
    m₁ = -((fx-fy)/(x-y))*m₂ := by
  field_simp [sub_ne_zero.mpr hne]
  linear_combination h₁-h₂

theorem conic_divided_diff (x y eps wx wy : ℂ) (hne : x ≠ y) :
    ((x^2+eps*wx)-(y^2+eps*wy))/(x-y) =
      x+y+eps*((wx-wy)/(x-y)) := by
  field_simp [sub_ne_zero.mpr hne]
  ring

/-- Literal Laurent direction used in the original partial normal
chart. Only the middle monomial and the inverse product survive
the two moment projections in the subsequent proof. -/
theorem laurent_divided_diff (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : x ≠ y) :
    ((x^5-1/x)-(y^5-1/y))/(x-y) =
      x^4+x^3*y+x^2*y^2+x*y^3+y^4+1/(x*y) := by
  field_simp [hx,hy,sub_ne_zero.mpr hne]
  ring

#print axioms conormal_iff
#print axioms conic_left
#print axioms conic_right
#print axioms loewner_offdiag
#print axioms laurent_divided_diff
end ResearchVerification.Friedland.RectH2.LoewnerNormal
