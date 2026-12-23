import EvenDivisorPriorEliminate1550
import EvenDivisorJointTail1550
namespace RectangularH3.EvenDivisor
open Matrix RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

/-- Literal row contraction in the target quotient. The same
coordinate equivalence used by the ordinary tail is used here. -/
theorem joint_mark_row_read1550 {R m B k l q:ℕ}
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (Y:Matrix (Fin B) (Fin m) ℂ)
    (w:Fin R→Fin m→PriorCols1550 m q→ℂ) (u:ℕ) (P:Matrix (Fin k) (Fin 2×Fin B) ℂ)
    (F:Form1442 l k) (j:Fin R) (i:Fin m) :
    (jointTests1550 t ζ Y w u P*ᵥformCoordinateEquiv1520 l k F) (.inr j,i)=
      dotProduct (F (ζ i)) (fun r=>∑ b,P r (0,b)*markedMoment1405 t Y
        (fun j h=>w j i (.inl h)) u j i b) := by
  classical
  rw [←LinearMap.toMatrix'_mulVec F (ζ i)]
  change (∑ rx:Fin k×Fin l,(∑ b:Fin B,P rx.1 (0,b)*
       markedMoment1405 t Y (fun j h=>w j i (.inl h)) u j i b)*ζ i rx.2*F.toMatrix' rx.1 rx.2)=_
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro r _
  apply Finset.sum_congr rfl;intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro x _
  ring

/-- Consume the literal quotient form of Eq.24, retaining all prior
receiver ordinary vectors. Kernel correction removes their exact
terms; this yields the original remaining row without replacing the
source by separate independently chosen marked weights. -/
theorem joint_eq24_consume1550 {R m B k l q:ℕ}
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (Y:Matrix (Fin B) (Fin m) ℂ)
    (G:Fin q→Matrix (Fin k) (Fin 2×Fin B) ℂ)
    (w:Fin R→Fin m→PriorCols1550 m q→ℂ) (u:ℕ) (P:Matrix (Fin k) (Fin 2×Fin B) ℂ)
    (F:Form1442 l k) (x:Fin m→Fin q→Fin k→ℂ)
    (ε:ℂ) (he:ε≠0)
    (hW:∀j i,(priorTest1550 t Y G i).mulVec (w j i)=0)
    (hOrd:∀ h:Fin 2,∀ i,dotProduct (F (ζ i)) (fun r=>∑ b,P r (h,b)*Y b i)=0)
    (hPriorOrd:∀ i g h,dotProduct (x i g) (fun r=>∑ b,G g r (h,b)*Y b i)=0)
    (hEq24:∀ i (v:Fin m→ℂ),Y.mulVec v=0→
      (∑ g,dotProduct (x i g) (fun r=>∑ b,G g r (0,b)*(Y.mulVec (fun j=>t j*v j)) b))+
        ε*dotProduct (F (ζ i)) (fun r=>∑ b,P r (0,b)*
          markedMoment1405 t Y (fun _ :Fin 1=>v) u 0 i b)=0) :
    F∈markedResidual1520 (jointTests1550 t ζ Y w u P) := by
  apply (markedResidual_mem1520 _ F).mpr
  funext row
  rcases row with ⟨h|j,i⟩
  · change (paperRawQuotientTests1405 t ζ Y (fun j c=>w j i (.inl c)) u P*ᵥ
       formCoordinateEquiv1520 l k F) (.inl h,i)=0
    rw [paper_raw_ordinary_read1520]
    exact hOrd h i
  · rw [joint_mark_row_read1550]
    have hc:=prior_joint_cancels1550 t Y G i (x i) (w j i) (hW j i) (hPriorOrd i)
    have hh:=hEq24 i (w j i∘Sum.inl) hc.1
    have hsum:(∑ g,dotProduct (x i g) (fun r=>∑ b,G g r (0,b)*
      (Y.mulVec (fun j₁=>t j₁*(w j i∘Sum.inl) j₁)) b))=0 :=
        Finset.sum_eq_zero (fun g _=>hc.2 g)
    rw [hsum,zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_left he
#print axioms joint_mark_row_read1550
#print axioms joint_eq24_consume1550
end
end RectangularH3.EvenDivisor
