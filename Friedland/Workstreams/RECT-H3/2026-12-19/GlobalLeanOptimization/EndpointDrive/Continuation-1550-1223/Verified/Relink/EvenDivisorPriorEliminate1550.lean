import EvenDivisorJointPrior1550
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- §6.157: at the leading ε coefficient the original ordinary
conditions together with the actual prior stacked surjection force
every prior receiver value to be zero. The extra coefficients are
ordinary columns, not new derivative inputs. -/
theorem prior_full_values_zero1550 {m B q k:ℕ}
    (t:Fin m→ℂ) (Y:Matrix (Fin B) (Fin m) ℂ)
    (G:Fin q→Matrix (Fin k) (Fin 2×Fin B) ℂ) (i:Fin m)
    (x:Fin q→Fin k→ℂ)
    (hS:Function.Surjective (priorTest1550 t Y G i).mulVec)
    (hOrd:∀ g h, dotProduct (x g) (fun r=>∑ b,G g r (h,b)*Y b i)=0)
    (hLead:∀ v:Fin m→ℂ,Y.mulVec v=0→
       (∑ g,dotProduct (x g) (fun r=>∑ b,G g r (0,b)*(Y.mulVec (fun j=>t j*v j)) b))=0) :
    x=0 := by
  classical
  have hAll (z:Fin q×Fin k→ℂ): (∑ gr,x gr.1 gr.2*z gr)=0:=by
    obtain ⟨w,hw⟩:=hS (Sum.elim (fun _=>0) z)
    rw [priorTest_read1550] at hw
    let v:=w∘Sum.inl
    have hv:Y.mulVec v=0:=by funext b;exact congrFun hw (.inl b)
    have hrow (g:Fin q)(r:Fin k):z (g,r)=
      (∑ b,G g r (0,b)*(Y.mulVec (fun j=>t j*v j)) b)+
        ∑ h:Fin 2,(∑ b,G g r (h,b)*Y b i)*w (.inr (g,h)) := (congrFun hw (.inr (g,r))).symm
    rw [Fintype.sum_prod_type]
    simp_rw [hrow,mul_add,Finset.sum_add_distrib]
    have hMain:(∑ g,∑ r,x g r*(∑ b,G g r (0,b)*(Y.mulVec (fun j=>t j*v j)) b))=0:=hLead v hv
    have hComp (g:Fin q):
        (∑ r,x g r*(∑ h:Fin 2,(∑ b,G g r (h,b)*Y b i)*w (.inr (g,h))))=0:=by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro h _
      calc
        _=(∑ r,x g r*(∑ b,G g r (h,b)*Y b i))*w (.inr (g,h)):=by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl;intro r _;ring
        _=0:=by rw [show (∑ r,x g r*(∑ b,G g r (h,b)*Y b i))=0 from hOrd g h,zero_mul]
    rw [hMain]
    simp only [hComp,Finset.sum_const_zero,add_zero]
  funext g r
  have h:=hAll (fun gr=>if gr=(g,r) then (1:ℂ) else 0)
  simpa [mul_ite] using h

/-- The same joint kernel vector makes all earlier derivative terms
zero against their ordinary-annihilating receiver forms. This is
the literal reason the remaining row may be divided by ε. -/
theorem prior_joint_cancels1550 {m B q k:ℕ}
    (t:Fin m→ℂ) (Y:Matrix (Fin B) (Fin m) ℂ)
    (G:Fin q→Matrix (Fin k) (Fin 2×Fin B) ℂ) (i:Fin m)
    (x:Fin q→Fin k→ℂ) (w:PriorCols1550 m q→ℂ)
    (hw:(priorTest1550 t Y G i).mulVec w=0)
    (hOrd:∀ g h,dotProduct (x g) (fun r=>∑ b,G g r (h,b)*Y b i)=0) :
    Y.mulVec (w∘Sum.inl)=0 ∧ ∀ g,
      dotProduct (x g) (fun r=>∑ b,G g r (0,b)*(Y.mulVec (fun j=>t j*w (.inl j))) b)=0 := by
  rw [priorTest_read1550] at hw
  refine ⟨?_,?_⟩
  · funext b
    exact congrFun hw (.inl b)
  · intro g
    have hrow (r:Fin k):
        (∑ b,G g r (0,b)*(Y.mulVec (fun j=>t j*w (.inl j))) b)=
        -(∑ h:Fin 2,(∑ b,G g r (h,b)*Y b i)*w (.inr (g,h))) := by
      have hh:=congrFun hw (.inr (g,r))
      change _+_=0 at hh
      exact eq_neg_of_add_eq_zero_left hh
    simp only [dotProduct,hrow,mul_neg,Finset.sum_neg_distrib]
    apply neg_eq_zero.mpr
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro h _
    calc
      _=(∑ r,x g r*(∑ b,G g r (h,b)*Y b i))*w (.inr (g,h)):=by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl;intro r _;ring
      _=0:=by rw [show (∑ r,x g r*(∑ b,G g r (h,b)*Y b i))=0 from hOrd g h,zero_mul]
#print axioms prior_full_values_zero1550
#print axioms prior_joint_cancels1550
end
end RectangularH3.EvenDivisor
