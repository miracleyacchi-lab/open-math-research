import ResearchVerification.Friedland.OddBorderConormal

/-! Actual old-point evaluations on a distinguished coordinate and
disjoint ordinary coordinate pairs. These lemmas provide an independent
composition interface for the full odd-width border construction. -/

namespace ResearchVerification.Friedland.OddBorderPairAssembly

open scoped BigOperators
open OddBorderConormal OddBorderFreeCoordinates

variable {I D R : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

def pairX (next : I ≃ I) (i : I) (j : I) : ℂ :=
  (if j=i then 1 else 0)+(if j=next i then 1 else 0)

def pairY (theta : I → ℂ) (r : I × D) : Option (D × Fin 2) → ℂ
  | none => 0
  | some (d,k) => if d=r.2 then if k=0 then 1 else theta r.1 else 0

omit [Fintype I] [DecidableEq I] in
/-- Evaluating the actual two-coordinate supported vector. -/
theorem pair_eval (theta : I → ℂ) (r : I × D)
    (p : Option (D × Fin 2) → ℂ) :
    (∑ d, p d*pairY theta r d)=
      p (some (r.2,0))+theta r.1*p (some (r.2,1)) := by
  simp only [Fintype.sum_option,pairY,mul_zero,zero_add,Fintype.sum_prod_type]
  calc
    _ = ∑ d : D, if d=r.2 then
        p (some (d,0))+p (some (d,1))*theta r.1 else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d=r.2 <;> simp [hd,Fin.sum_univ_two]
    _ = _ := by simp [mul_comm]

theorem pair_first_eval (next : I ≃ I) (i : I) (f : I → ℂ) :
    (∑ j, pairX next i j*f j)=f i+f (next i) := by
  simp [pairX,add_mul,Finset.sum_add_distrib,ite_mul]

/-- The actual cyclic old points eliminate every ordinary covector
pair simultaneously, with any two injective head-slope functions. -/
theorem ordinary_pairs_zero (next : I ≃ I) (hne : ∀ i, next i≠i)
    (t theta : I → ℂ) (ht : Function.Injective t) (hθ : Function.Injective theta)
    (p : I → Option (D × Fin 2) → ℂ)
    (h0 : ∀ r : I × D, (∑ i, pairX next r.1 i*(∑ d,p i d*pairY theta r d))=0)
    (h1 : ∀ r : I × D, (∑ i, t i*pairX next r.1 i*(∑ d,p i d*pairY theta r d))=0) :
    ∀ i d k, p i (some (d,k))=0 := by
  intro i d k
  let x : I → ℂ := fun j => p j (some (d,0))
  let y : I → ℂ := fun j => p j (some (d,1))
  have H0 (j : I) : (x j+theta j*y j)+(x (next j)+theta j*y (next j))=0 := by
    have H := h0 (j,d)
    simp_rw [pair_eval] at H
    rw [pair_first_eval] at H
    exact H
  have H1 (j : I) : t j*(x j+theta j*y j)+
      t (next j)*(x (next j)+theta j*y (next j))=0 := by
    have H := h1 (j,d)
    simp_rw [pair_eval] at H
    have he : (∑ i, t i*pairX next j i*(p i (some (d,0))+theta j*p i (some (d,1))))=
        ∑ i, pairX next j i*(t i*(p i (some (d,0))+theta j*p i (some (d,1)))) := by
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [he,pair_first_eval] at H
    exact H
  obtain ⟨hx,hy⟩ := cycle_pair_zero next hne t theta ht hθ x y H0 H1
  fin_cases k
  · exact congrFun hx i
  · exact congrFun hy i

def coupledPad (v : ℂ) : Option (D × Fin 2) → ℂ
  | none => v
  | some _ => 0

omit [DecidableEq D] in
/-- The distinguished-coordinate old points do not see any ordinary
coordinate. This statement is an exact finite sum identity. -/
theorem coupled_eval (p : Option (D × Fin 2) → ℂ) (v : ℂ) :
    (∑ d,p d*coupledPad v d)=p none*v := by
  simp [Fintype.sum_option,coupledPad]

/-- Compose ordinary cyclic pairs with any actual detector of the
coupled coordinate. No assumption about generic local ranks is made. -/
theorem assemble (next : I ≃ I) (hne : ∀ i, next i≠i)
    (t theta : I → ℂ) (ht : Function.Injective t)
    (ht2 : Function.Injective (fun i => t i^2)) (hθ : Function.Injective theta)
    (W : R → I → ℂ)
    (hstar : ∀ p q : I → ℂ, (∀ i,p i=t i^3*q i) →
      (∀ r, (∑ i,W r i*p i)=0) →
      (∀ r, (∑ i,t i*W r i*p i)=0) →
      (∀ r, (∑ i,W r i*q i)=0) →
      (∀ r, (∑ i,t i^2*W r i*q i)=0) → p=0 ∧ q=0) :
    FreeDetector (D:=D × Fin 2) t
      (fun r : (I × D) ⊕ R => r.elim (fun p => pairX next p.1) W)
      (fun r : (I × D) ⊕ R => r.elim (pairY theta) (fun _ => coupledPad 1))
      (fun r : (I × D) ⊕ R => r.elim (pairY theta) (fun _ => coupledPad 1)) := by
  intro p q hrel hp0 hp1 hq0 hq1
  have hp := ordinary_pairs_zero next hne t theta ht hθ p
    (fun r => hp0 (.inl r)) (fun r => hp1 (.inl r))
  have hq := ordinary_pairs_zero next hne (fun i => t i^2) theta ht2 hθ q
    (fun r => hq0 (.inl r)) (fun r => hq1 (.inl r))
  obtain ⟨hp',hq'⟩ := hstar (fun i => p i none) (fun i => q i none) hrel
    (fun r => by simpa only [Sum.elim_inr,coupled_eval,mul_one] using hp0 (.inr r))
    (fun r => by simpa only [Sum.elim_inr,coupled_eval,mul_one] using hp1 (.inr r))
    (fun r => by simpa only [Sum.elim_inr,coupled_eval,mul_one] using hq0 (.inr r))
    (fun r => by simpa only [Sum.elim_inr,coupled_eval,mul_one] using hq1 (.inr r))
  constructor
  · funext i d
    cases d with
    | none => exact congrFun hp' i
    | some d => exact hp i d.1 d.2
  · funext i d
    cases d with
    | none => exact congrFun hq' i
    | some d => exact hq i d.1 d.2

#print axioms ordinary_pairs_zero
#print axioms assemble

end ResearchVerification.Friedland.OddBorderPairAssembly
