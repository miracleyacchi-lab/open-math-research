import ResearchVerification.Friedland.OddBorderMixedAssembly

/-! Disjoint first-axis blocks of genuine mixed-coordinate old points.
Each block is independently detected using its own first support;
the two long factors at a point are unchanged. -/

namespace ResearchVerification.Friedland.OddMixedBlocks

open scoped BigOperators
open OddBorderMixedAssembly

section Sum

variable {I J R S : Type} [Fintype I] [Fintype J]

def sumX (X : R → I → ℂ) (X' : S → J → ℂ) : R ⊕ S → I ⊕ J → ℂ
  | .inl r,.inl i => X r i
  | .inr r,.inr i => X' r i
  | _,_ => 0

/-- The four evaluation systems restrict to the two disjoint blocks
by exact summation over the actual supported first factors. -/
theorem sum_detector (t : I → ℂ) (t' : J → ℂ)
    (X : R → I → ℂ) (Y Z : R → Fin 2 → ℂ)
    (X' : S → J → ℂ) (Y' Z' : S → Fin 2 → ℂ)
    (h : MixedDetector t X Y Z) (h' : MixedDetector t' X' Y' Z') :
    MixedDetector (Sum.elim t t') (sumX X X') (Sum.elim Y Y') (Sum.elim Z Z') := by
  intro p q v w hrel h0 h1 h2 h3
  obtain ⟨hp,hq,hv,hw⟩ := h
    (fun i => p (.inl i)) (fun i => q (.inl i))
    (fun i => v (.inl i)) (fun i => w (.inl i))
    (fun i => hrel (.inl i))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h0 (.inl r))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h1 (.inl r))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h2 (.inl r))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h3 (.inl r))
  obtain ⟨hp',hq',hv',hw'⟩ := h'
    (fun i => p (.inr i)) (fun i => q (.inr i))
    (fun i => v (.inr i)) (fun i => w (.inr i))
    (fun i => hrel (.inr i))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h0 (.inr r))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h1 (.inr r))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h2 (.inr r))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h3 (.inr r))
  refine ⟨?_,?_,?_,?_⟩
  · funext i
    cases i with
    | inl i => exact congrFun hp i
    | inr i => exact congrFun hp' i
  · funext i
    cases i with
    | inl i => exact congrFun hq i
    | inr i => exact congrFun hq' i
  · funext i
    cases i with
    | inl i => exact congrFun hv i
    | inr i => exact congrFun hv' i
  · funext i
    cases i with
    | inl i => exact congrFun hw i
    | inr i => exact congrFun hw' i

end Sum

section Product

variable {G I R : Type} [Fintype G] [DecidableEq G] [Fintype I]

def prodX (X : G → R → I → ℂ) (r : G × R) (i : G × I) : ℂ :=
  if i.1=r.1 then X r.1 r.2 i.2 else 0

def prodY (Y : G → R → Fin 2 → ℂ) (r : G × R) : Fin 2 → ℂ := Y r.1 r.2

def prodT (t : G → I → ℂ) (i : G × I) : ℂ := t i.1 i.2

/-- Summation over the entire first axis exactly recovers a local
weighted evaluation for the group of the actual old point. -/
theorem weighted_prod (X : G → R → I → ℂ) (g : G) (r : R)
    (u v : G × I → ℂ) :
    (∑ i, u i*prodX X (g,r) i*v i)=∑ i, u (g,i)*X g r i*v (g,i) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ h : G, if h=g then ∑ i : I,u (g,i)*X g r i*v (g,i) else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      by_cases hh : h=g
      · subst h
        simp [prodX]
      · simp [prodX,hh]
    _ = _ := by simp

/-- Arbitrarily many disjoint copies of a detector, with possibly
different genuine head slopes in every group. -/
theorem product_detector (t : G → I → ℂ)
    (X : G → R → I → ℂ) (Y Z : G → R → Fin 2 → ℂ)
    (h : ∀ g, MixedDetector (t g) (X g) (Y g) (Z g)) :
    MixedDetector (prodT t) (prodX X) (prodY Y) (prodY Z) := by
  intro p q v w hrel h0 h1 h2 h3
  have hall (g : G) :
      (∀ i, p (g,i)=0) ∧ (∀ i,q (g,i)=0) ∧
      (∀ i,v (g,i)=0) ∧ (∀ i,w (g,i)=0) := by
    obtain ⟨hp,hq,hv,hw⟩ := h g
      (fun i => p (g,i)) (fun i => q (g,i))
      (fun i => v (g,i)) (fun i => w (g,i))
      (fun i => hrel (g,i))
      (fun r => by
        have H := weighted_prod X g r (fun _ => 1)
          (fun i => prodY Z (g,r) 0*p i+prodY Z (g,r) 1*v i)
        simp only [one_mul,prodY] at H
        exact H.symm.trans (h0 (g,r)))
      (fun r => by
        have H := weighted_prod X g r (prodT t)
          (fun i => prodY Z (g,r) 0*p i+prodY Z (g,r) 1*v i)
        exact H.symm.trans (h1 (g,r)))
      (fun r => by
        have H := weighted_prod X g r (fun _ => 1)
          (fun i => prodY Y (g,r) 0*q i+prodY Y (g,r) 1*w i)
        simp only [one_mul,prodY] at H
        exact H.symm.trans (h2 (g,r)))
      (fun r => by
        have H := weighted_prod X g r (fun i => (prodT t i)^2)
          (fun i => prodY Y (g,r) 0*q i+prodY Y (g,r) 1*w i)
        exact H.symm.trans (h3 (g,r)))
    exact ⟨fun i => congrFun hp i,fun i => congrFun hq i,
      fun i => congrFun hv i,fun i => congrFun hw i⟩
  exact ⟨funext fun i => (hall i.1).1 i.2,
    funext fun i => (hall i.1).2.1 i.2,
    funext fun i => (hall i.1).2.2.1 i.2,
    funext fun i => (hall i.1).2.2.2 i.2⟩

end Product

#print axioms sum_detector
#print axioms product_detector

end ResearchVerification.Friedland.OddMixedBlocks
