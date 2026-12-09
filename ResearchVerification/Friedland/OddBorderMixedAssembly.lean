import ResearchVerification.Friedland.OddBorderPairAssembly
import ResearchVerification.Friedland.OddBorderFive

/-! When the ordinary old coordinate count is odd, separate one
uncoupled coordinate. The remaining two-coordinate system is solved
with actual old triples and can be composed with arbitrary cyclic pairs. -/

namespace ResearchVerification.Friedland.OddBorderMixedAssembly

open scoped BigOperators
open OddBorderConormal OddBorderPairAssembly OddBorderFreeCoordinates

variable {I D R : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

def MixedDetector (t : I → ℂ) (X : R → I → ℂ) (Y Z : R → Fin 2 → ℂ) : Prop :=
  ∀ p q v w : I → ℂ, (∀ i,p i=t i^3*q i) →
    (∀ r, (∑ i,X r i*(Z r 0*p i+Z r 1*v i))=0) →
    (∀ r, (∑ i,t i*X r i*(Z r 0*p i+Z r 1*v i))=0) →
    (∀ r, (∑ i,X r i*(Y r 0*q i+Y r 1*w i))=0) →
    (∀ r, (∑ i,t i^2*X r i*(Y r 0*q i+Y r 1*w i))=0) →
    p=0 ∧ q=0 ∧ v=0 ∧ w=0

theorem five_detector : MixedDetector OddBorderFive.T
    OddBorderFive.X OddBorderFive.Y OddBorderFive.Z :=
  OddBorderFive.five_mixed_zero

abbrev Ordinary (D : Type) := (D × Fin 2) ⊕ Unit

def liftPair (v : Option (D × Fin 2) → ℂ) : Option (Ordinary D) → ℂ
  | none => 0
  | some (.inl d) => v (some d)
  | some (.inr _) => 0

def liftMixed (v : Fin 2 → ℂ) : Option (Ordinary D) → ℂ
  | none => v 0
  | some (.inl _) => 0
  | some (.inr _) => v 1

def restrictPair (p : Option (Ordinary D) → ℂ) : Option (D × Fin 2) → ℂ
  | none => 0
  | some d => p (some (.inl d))

omit [DecidableEq D] in
theorem eval_liftPair (p : Option (Ordinary D) → ℂ)
    (v : Option (D × Fin 2) → ℂ) :
    (∑ d,p d*liftPair v d)=∑ d,restrictPair p d*v d := by
  simp [Fintype.sum_option,Fintype.sum_sum_type,liftPair,restrictPair]

omit [DecidableEq D] in
theorem eval_liftMixed (p : Option (Ordinary D) → ℂ) (v : Fin 2 → ℂ) :
    (∑ d,p d*liftMixed v d)=v 0*p none+v 1*p (some (.inr ())) := by
  simp [Fintype.sum_option,Fintype.sum_sum_type,liftMixed,mul_comm]

/-- Combine a genuine two-coordinate detector and any number of cyclic
pairs. The same old-point factors occur in all four equations. -/
theorem mixed_assemble (next : I ≃ I) (hne : ∀ i,next i≠i)
    (t theta : I → ℂ) (ht : Function.Injective t)
    (ht2 : Function.Injective (fun i => t i^2)) (hθ : Function.Injective theta)
    (X : R → I → ℂ) (Y Z : R → Fin 2 → ℂ)
    (hdet : MixedDetector t X Y Z) :
    FreeDetector (D:=Ordinary D) t
      (fun r : (I × D) ⊕ R => r.elim (fun u => pairX next u.1) X)
      (fun r : (I × D) ⊕ R => r.elim (fun u => liftPair (pairY theta u)) (fun r => liftMixed (Y r)))
      (fun r : (I × D) ⊕ R => r.elim (fun u => liftPair (pairY theta u)) (fun r => liftMixed (Z r))) := by
  intro p q hrel hp0 hp1 hq0 hq1
  have hp := ordinary_pairs_zero next hne t theta ht hθ
    (fun i => restrictPair (p i))
    (fun r => by simpa only [Sum.elim_inl,eval_liftPair] using hp0 (.inl r))
    (fun r => by simpa only [Sum.elim_inl,eval_liftPair] using hp1 (.inl r))
  have hq := ordinary_pairs_zero next hne (fun i => t i^2) theta ht2 hθ
    (fun i => restrictPair (q i))
    (fun r => by simpa only [Sum.elim_inl,eval_liftPair] using hq0 (.inl r))
    (fun r => by simpa only [Sum.elim_inl,eval_liftPair] using hq1 (.inl r))
  obtain ⟨hp',hq',hv',hw'⟩ := hdet
    (fun i => p i none) (fun i => q i none)
    (fun i => p i (some (.inr ()))) (fun i => q i (some (.inr ()))) hrel
    (fun r => by simpa only [Sum.elim_inr,eval_liftMixed] using hp0 (.inr r))
    (fun r => by simpa only [Sum.elim_inr,eval_liftMixed] using hp1 (.inr r))
    (fun r => by simpa only [Sum.elim_inr,eval_liftMixed] using hq0 (.inr r))
    (fun r => by simpa only [Sum.elim_inr,eval_liftMixed] using hq1 (.inr r))
  constructor
  · funext i d
    cases d with
    | none => exact congrFun hp' i
    | some d =>
      cases d with
      | inl d => exact hp i d.1 d.2
      | inr d =>
        cases d
        exact congrFun hv' i
  · funext i d
    cases d with
    | none => exact congrFun hq' i
    | some d =>
      cases d with
      | inl d => exact hq i d.1 d.2
      | inr d =>
        cases d
        exact congrFun hw' i

#print axioms five_detector
#print axioms mixed_assemble

end ResearchVerification.Friedland.OddBorderMixedAssembly
