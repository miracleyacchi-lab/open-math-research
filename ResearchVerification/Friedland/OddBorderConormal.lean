import ResearchVerification.Friedland.OddBorderRadial
import ResearchVerification.Friedland.OddBorderFreeCoordinates

/-! Separate the exact odd-border normal-form argument from the
combinatorial choice of the old points. The old-point detector below
must use actual shared factor triples, not an independent arbitrary
linear map. -/

namespace ResearchVerification.Friedland.OddBorderConormal

open BorderNormalForm OddBorderRadial OddBorderPolynomial
open scoped BigOperators

variable {I D R : Type} [Fintype I] [Fintype D]

/-- The four actual old-point constraints on the free covectors.
The distinguished coordinate is none, with p=t^3*q there. -/
def FreeDetector (t : I → ℂ) (X : R → I → ℂ) (Y Z : R → Option D → ℂ) : Prop :=
  ∀ p q : I → Option D → ℂ,
    (∀ i, p i none=t i^3*q i none) →
    (∀ r, (∑ i, X r i*(∑ d, p i d*Z r d))=0) →
    (∀ r, (∑ i, t i*X r i*(∑ d, p i d*Z r d))=0) →
    (∀ r, (∑ i, X r i*(∑ d, q i d*Y r d))=0) →
    (∀ r, (∑ i, t i^2*X r i*(∑ d, q i d*Y r d))=0) →
    p=0 ∧ q=0

def padFree {s : ℕ} (v : Option D → ℂ) : Old s D → ℂ
  | .inl _ => 0
  | .inr d => v d

def padOld {s : ℕ} (v : Option D → ℂ) : Axis (Old s D) → ℂ
  | .inl _ => 0
  | .inr j => padFree v j

/-- Evaluate a normal-form slice against a head basis vector and
an actual old-point long factor. -/
theorem left_eval (s : ℕ) (t c : ℂ) (p q : Old s D → ℂ)
    (F : Axis (Old s D) → Axis (Old s D) → ℂ)
    (hform : ∀ j k, F j k = head t j*tail (zt t) p k+
      tail (yt t) q j*head (t^2) k+c*head t j*head (t^2) k)
    (h : Fin 2) (v : Option D → ℂ) :
    (∑ k, F (.inl h) k*padOld v k)=
      head (B:=Old s D) t (.inl h)*(∑ d : Option D,p (.inr d)*v d) := by
  simp only [Fintype.sum_sum_type,padOld,padFree,mul_zero,Finset.sum_const_zero,zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [hform]
  simp [head,tail,mul_assoc]

theorem right_eval (s : ℕ) (t c : ℂ) (p q : Old s D → ℂ)
    (F : Axis (Old s D) → Axis (Old s D) → ℂ)
    (hform : ∀ j k, F j k = head t j*tail (zt t) p k+
      tail (yt t) q j*head (t^2) k+c*head t j*head (t^2) k)
    (h : Fin 2) (v : Option D → ℂ) :
    (∑ j, F j (.inl h)*padOld v j)=
      head (B:=Old s D) (t^2) (.inl h)*(∑ d : Option D,q (.inr d)*v d) := by
  simp only [Fintype.sum_sum_type,padOld,padFree,mul_zero,Finset.sum_const_zero,zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [hform]
  simp only [head,tail,zero_mul,add_zero,zero_add,mul_zero]
  ring

/-- A single actual free detector, the literal extra-point equations,
and the normal form eliminate the entire odd border conormal. -/
theorem odd_conormal (s : ℕ) (hs : 3 ≤ s)
    (t : I → ℂ) (ht : Function.Injective t)
    (e : ∀ i : I, Fin (2*s) ≃ {j : I // j≠i})
    (X : R → I → ℂ) (Y Z : R → Option D → ℂ)
    (hdet : FreeDetector t X Y Z)
    (F : I → Axis (Old s D) → Axis (Old s D) → ℂ)
    (hOld : ∀ i j k, F i (.inr j) (.inr k)=0)
    (hL : ∀ i j, leftArm (F i) (point ((t i)^2) (zt (t i))) j=0)
    (hR : ∀ i k, rightArm (F i) (point (t i) (yt (t i))) k=0)
    (hRad : ∀ i j, BorderNormalForm.eval (F i) (point (t j) (yt (t j)))
      (point ((t j)^2) (zt (t j)))=0)
    (hP : ∀ r h, (∑ i, X r i*(∑ k, F i (.inl h) k*padOld (Z r) k))=0)
    (hQ : ∀ r h, (∑ i, X r i*(∑ j, F i j (.inl h)*padOld (Y r) j))=0) :
    F=0 := by
  choose p q c hform using fun i =>
    normal_form (F i) (t i) ((t i)^2) (yt (t i)) (zt (t i))
      (hOld i) (hL i) (hR i)
  have hpoly (i : I) : equation s (t i) (c i) (p i (.inr none)) (q i (.inr none))
      (fun b => p i (.inl b)) (fun b => q i (.inl b))=0 := by
    let nodes : Fin (2*s) → ℂ := fun j => t (e i j).val
    have hinj : Function.Injective nodes := by
      intro j k he
      apply (e i).injective
      apply Subtype.ext
      exact ht he
    have hne (j : Fin (2*s)) : nodes j≠t i :=
      fun he => (e i j).property (ht he)
    exact radial_polynomial_zero s hs (t i) (c i) (p i) (q i) (F i)
      (hform i) nodes hinj hne (fun j => hRad i (e i j).val)
  let pf : I → Option D → ℂ := fun i d => p i (.inr d)
  let qf : I → Option D → ℂ := fun i d => q i (.inr d)
  have hrel (i : I) : pf i none=t i^3*qf i none :=
    (coupled_relation s hs (t i) (c i) (pf i none) (qf i none)
      (fun b => p i (.inl b)) (fun b => q i (.inl b)) (hpoly i)).2
  have hp (r : R) (h : Fin 2) :
      (∑ i, X r i*(head (B:=Old s D) (t i) (.inl h)*
        (∑ d, pf i d*Z r d)))=0 := by
    have H := hP r h
    simp_rw [left_eval s _ _ _ _ _ (hform _)] at H
    exact H
  have hq (r : R) (h : Fin 2) :
      (∑ i, X r i*(head (B:=Old s D) ((t i)^2) (.inl h)*
        (∑ d, qf i d*Y r d)))=0 := by
    have H := hQ r h
    simp_rw [right_eval s _ _ _ _ _ (hform _)] at H
    exact H
  have hp0 (r : R) : (∑ i, X r i*(∑ d, pf i d*Z r d))=0 := by
    simpa [head] using hp r 1
  have hq0 (r : R) : (∑ i, X r i*(∑ d, qf i d*Y r d))=0 := by
    simpa [head] using hq r 1
  have hp1 (r : R) : (∑ i, t i*X r i*(∑ d, pf i d*Z r d))=0 := by
    have H := hp r 0
    simp only [head,if_true,mul_neg,Finset.sum_neg_distrib] at H
    have he : (∑ i, X r i*(t i*(∑ d, pf i d*Z r d)))=0 := by
      simpa using H
    rw [← he]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hq1 (r : R) : (∑ i, t i^2*X r i*(∑ d, qf i d*Y r d))=0 := by
    have H := hq r 0
    simp only [head,if_true,mul_neg,Finset.sum_neg_distrib] at H
    have he : (∑ i, X r i*(t i^2*(∑ d, qf i d*Y r d)))=0 := by
      simpa using H
    rw [← he]
    apply Finset.sum_congr rfl
    intro i _
    ring
  obtain ⟨hpz,hqz⟩ := hdet pf qf hrel hp0 hp1 hq0 hq1
  have hfinal (i : I) : p i=0 ∧ q i=0 ∧ c i=0 := by
    have hpF (d : Option D) : p i (.inr d)=0 := congrFun (congrFun hpz i) d
    have hqF (d : Option D) : q i (.inr d)=0 := congrFun (congrFun hqz i) d
    have H := hpoly i
    rw [hpF none,hqF none] at H
    obtain ⟨hpR,hqR,hc⟩ := reserved_zero s hs (t i) (c i) _ _ H
    refine ⟨?_,?_,hc⟩
    · funext d
      cases d with
      | inl b => exact congrFun hpR b
      | inr d => exact hpF d
    · funext d
      cases d with
      | inl b => exact congrFun hqR b
      | inr d => exact hqF d
  funext i j k
  obtain ⟨hp',hq',hc⟩ := hfinal i
  rw [hform,hp',hq',hc]
  cases j <;> cases k <;> simp [tail]

#print axioms odd_conormal

end ResearchVerification.Friedland.OddBorderConormal
