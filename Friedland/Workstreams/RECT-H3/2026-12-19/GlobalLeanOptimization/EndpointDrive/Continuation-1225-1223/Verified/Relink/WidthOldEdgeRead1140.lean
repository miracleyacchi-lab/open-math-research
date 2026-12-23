import WidthRowReadback1140
import WidthPhysicalConormal1140
import Mathlib.Tactic.LinearCombination
namespace RectangularH3.WidthStep
open scoped BigOperators
variable {A B C : Type*}
  [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]

omit [Fintype B] in
theorem old_strip_B1140 (Q : Plus B→Plus C→ℂ) (v : C→ℂ) (s : ℂ)
    (hOld : ∀ b c,Q (.inl b) (.inl c)=0)
    (h : ∀ j, ∑ k,addSlope1140 v s k*Q j k=0) (b : B) :
    Q (.inl b) (.inr 0) = -s*Q (.inl b) (.inr 1) := by
  have hh := h (.inl b)
  simp [addSlope1140,Fintype.sum_sum_type,Fin.sum_univ_two,hOld] at hh
  linear_combination hh

omit [Fintype C] in
theorem old_strip_C1140 (Q : Plus B→Plus C→ℂ) (u : B→ℂ) (s : ℂ)
    (hOld : ∀ b c,Q (.inl b) (.inl c)=0)
    (h : ∀ k, ∑ j,addSlope1140 u s j*Q j k=0) (c : C) :
    Q (.inr 0) (.inl c) = -s*Q (.inr 1) (.inl c) := by
  have hh := h (.inl c)
  simp [addSlope1140,Fintype.sum_sum_type,Fin.sum_univ_two,hOld] at hh
  linear_combination hh

/-- The two old-edge columns at the new coordinates 0 and 1 eliminate
the two endpoint projections separately. -/
theorem isolate_two1140 {x y s t : ℂ} (hst : s≠t)
    (h1 : x+y=0) (h0 : (-s)*x+(-t)*y=0) : x=0 ∧ y=0 := by
  have hy : y=-x := by linear_combination h1
  rw [hy] at h0
  have h2 : (t-s)*x=0 := by linear_combination h0
  have hx : x=0 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hst.symm)
  simp [hx,hy]

theorem edge_sum1140 (p q : A) (h : p≠q) (f : A→ℂ) :
    (∑ i,(if i=p then 1 else if i=q then 1 else 0)*f i)=f p+f q := by
  have hh (i : A) :
      (if i=p then 1 else if i=q then 1 else 0)*f i =
        (if i=p then f i else 0)+(if i=q then f i else 0) := by
    by_cases hp : i=p
    · subst i
      simp [h]
    · simp [hp]
  simp_rw [hh,Finset.sum_add_distrib]
  simp

/-- Given own-arm equations at all rows, a single edge column set has
zero evaluation against both residual endpoint strips. -/
theorem strip_edge_B1140 (Q : Ten A (Plus B) (Plus C)→ℂ)
    (v : A→C→ℂ) (s : A→ℂ) (hs : Function.Injective s)
    (p q : A) (hpq : p≠q) (y : B→ℂ)
    (hOld : ∀ i b c,Q (i,.inl b,.inl c)=0)
    (hOwn : ∀ i j,∑ k, addSlope1140 (v i) (s i) k * Q (i,j,k)=0)
    (hEdge : ∀ k : Fin 2,
       (∑ i,(if i=p then 1 else if i=q then 1 else 0) *
         (∑ b,y b*Q (i,.inl b,.inr k)))=0) :
    (∑ b,y b*Q (p,.inl b,.inr 1))=0 ∧
    (∑ b,y b*Q (q,.inl b,.inr 1))=0 := by
  have h1 := hEdge 1
  have h0 := hEdge 0
  rw [edge_sum1140 p q hpq] at h1 h0
  have he (i : A) :
      (∑ b,y b*Q (i,.inl b,.inr 0)) =
      (-s i)*(∑ b,y b*Q (i,.inl b,.inr 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [old_strip_B1140 (fun j k=>Q (i,j,k)) (v i) (s i) (hOld i) (hOwn i) b]
    ring
  rw [he,he] at h0
  exact isolate_two1140 (fun he=>hpq (hs he)) h1 h0

theorem strip_edge_C1140 (Q : Ten A (Plus B) (Plus C)→ℂ)
    (u : A→B→ℂ) (s : A→ℂ) (hs : Function.Injective s)
    (p q : A) (hpq : p≠q) (z : C→ℂ)
    (hOld : ∀ i b c,Q (i,.inl b,.inl c)=0)
    (hOwn : ∀ i k,∑ j, addSlope1140 (u i) (s i) j * Q (i,j,k)=0)
    (hEdge : ∀ j : Fin 2,
       (∑ i,(if i=p then 1 else if i=q then 1 else 0) *
         (∑ c,z c*Q (i,.inr j,.inl c)))=0) :
    (∑ c,z c*Q (p,.inr 1,.inl c))=0 ∧
    (∑ c,z c*Q (q,.inr 1,.inl c))=0 := by
  have h1 := hEdge 1
  have h0 := hEdge 0
  rw [edge_sum1140 p q hpq] at h1 h0
  have he (i : A) :
      (∑ c,z c*Q (i,.inr 0,.inl c)) =
      (-s i)*(∑ c,z c*Q (i,.inr 1,.inl c)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [old_strip_C1140 (fun j k=>Q (i,j,k)) (u i) (s i) (hOld i) (hOwn i) c]
    ring
  rw [he,he] at h0
  exact isolate_two1140 (fun he=>hpq (hs he)) h1 h0

#print axioms old_strip_B1140
#print axioms old_strip_C1140
#print axioms isolate_two1140
#print axioms edge_sum1140
#print axioms strip_edge_B1140
#print axioms strip_edge_C1140
end RectangularH3.WidthStep
