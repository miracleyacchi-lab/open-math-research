import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Literal annihilator of the three genuine arms in a BOUNDARY 2-block.
Own first/third vectors are coordinate vectors and the two-vector yᵢ
is `(− Uᵢ.2, Uᵢ.1)`. The remaining third directions are the complement
indexed by D, not hypothetical tangent rows. -/
namespace RectangularH3.OddBoundary137

/-- The two possible first/second coordinate evaluations are independent. -/
theorem two_form_zero {x y : ℂ × ℂ} {u v : ℂ}
    (hp : x.1*y.2-x.2*y.1 ≠ 0)
    (hf : x.1*u+y.1*v=0) (hg : x.2*u+y.2*v=0) : u=0 ∧ v=0 := by
  have hu : (x.1*y.2-x.2*y.1)*u=0 := by
    linear_combination y.2*hf-y.1*hg
  have hv : (x.1*y.2-x.2*y.1)*v=0 := by
    linear_combination x.1*hg-x.2*hf
  exact ⟨(mul_eq_zero.mp hu).resolve_left hp,(mul_eq_zero.mp hv).resolve_left hp⟩

private theorem own_line {u : ℂ × ℂ} {s t : ℂ}
    (hn : u.1 ≠ 0 ∨ u.2 ≠ 0) (h : -(u.2)*s+u.1*t=0) :
    ∃ q : ℂ, s=u.1*q ∧ t=u.2*q := by
  by_cases h0 : u.1=0
  · have h2 := hn.resolve_left (fun hh => hh h0)
    have hs : s=0 := by
      rw [h0,zero_mul,add_zero,neg_mul,neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h2
    exact ⟨t/u.2,by rw [h0,zero_mul,hs], by rw [mul_comm,div_mul_cancel₀ _ h2]⟩
  · refine ⟨s/u.1,by rw [mul_comm,div_mul_cancel₀ _ h0],?_⟩
    apply mul_right_cancel₀ h0
    rw [mul_assoc,div_mul_cancel₀ _ h0]
    linear_combination h

abbrev OddBlockTensor (I D : Type*) := I → Fin 2 → (I ⊕ D) → ℂ

/-- The three actual sets of internal annihilator equations, before any
exterior labels are imposed. -/
def OwnAnnihilator {I D : Type*} (U : I → ℂ × ℂ) (T : OddBlockTensor I D) : Prop :=
  (∀ i p, -(U i).2*T p 0 (.inl i)+(U i).1*T p 1 (.inl i)=0) ∧
  (∀ i j, T i j (.inl i)=0) ∧
  (∀ i z, -(U i).2*T i 0 z+(U i).1*T i 1 z=0)

/-- All internal third columns vanish, and every residual plane row is
exactly its own prescribed form times a scalar on the quotient. -/
theorem own_annihilator_iff {I D : Type*} {U : I → ℂ × ℂ} {T : OddBlockTensor I D}
    (hn : ∀ i, (U i).1 ≠ 0 ∨ (U i).2 ≠ 0)
    (distinct : ∀ ⦃i p⦄, i ≠ p → (U i).1*(U p).2-(U i).2*(U p).1 ≠ 0) :
    OwnAnnihilator U T ↔ (∀ i j p, T i j (.inl p)=0) ∧
      ∃ f : I → D → ℂ, ∀ i z, T i 0 (.inr z)=(U i).1*f i z ∧ T i 1 (.inr z)=(U i).2*f i z := by
  constructor
  · rintro ⟨first,second,third⟩
    choose g hg using fun i z => own_line (hn i) (third i z)
    refine ⟨?_,fun i z => g i (.inr z),fun i z => hg i (.inr z)⟩
    intro i j p
    by_cases he : i=p
    · subst p
      exact second i j
    · have hf := first p i
      have hEq := hg i (.inl p)
      rw [hEq.1,hEq.2] at hf
      have hcoef : -((U i).1*(U p).2-(U i).2*(U p).1)*g i (.inl p)=0 := by
        linear_combination hf
      have hzero := (mul_eq_zero.mp hcoef).resolve_left (neg_ne_zero.mpr (distinct he))
      fin_cases j
      · exact hEq.1.trans (by rw [hzero,mul_zero])
      · exact hEq.2.trans (by rw [hzero,mul_zero])
  · rintro ⟨hg,f,hf⟩
    refine ⟨?_,fun i j => hg i j i,?_⟩
    · intro i p
      rw [hg p 0 i,hg p 1 i,mul_zero,mul_zero,zero_add]
    · rintro i (p|z)
      · rw [hg i 0 p,hg i 1 p,mul_zero,mul_zero,zero_add]
      · rw [(hf i z).1,(hf i z).2]
        ring

#print axioms two_form_zero
#print axioms own_annihilator_iff
end RectangularH3.OddBoundary137
