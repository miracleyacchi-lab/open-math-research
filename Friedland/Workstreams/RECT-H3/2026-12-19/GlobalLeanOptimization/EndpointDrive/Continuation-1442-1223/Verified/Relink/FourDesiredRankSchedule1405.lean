import FourMarkBudget1405
import FourDesiredCheck1405
import FourEpsilonRank1405
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- Each of the d actual test rows has real original column labels. The
two ordinary rows are padded into the initial e positions; marked rows
are reordered only by one permutation. Their full real test has rank
by the accepted common-root kill condition. -/
theorem desired_rank_of_schedule1405 {D e k m l:ℕ}
    (W:Fin (D+2)→ℕ) (col:∀j:Fin (D+2),Fin (W j)→Fin k)
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ)
    (ρ:Equiv.Perm (Fin D)) (hOrd:∀h:Fin 2,W (ordinaryIdx1405 h)≤e)
    (hKill:∀ X:Fin k→Fin l→ℂ,
      (∀ j i,dotProduct (ζ i) (fun x=>∑s:Fin (W j),t i^s.val*X (col j s) x)=0) → X=0) :
    let Wₘ:=fun j=>W (markedIdx1405 (ρ j))
    Function.Injective
      (paperDesiredTests1405 (W:=Wₘ) t ζ
        (fun h=>paddedTestColumn1405 (hOrd h) (col (ordinaryIdx1405 h)))
        (fun j=>testColumn1405 (col (markedIdx1405 (ρ j))))).mulVec := by
  classical
  let Wₘ:=fun j=>W (markedIdx1405 (ρ j))
  let M:=paperDesiredTests1405 (W:=Wₘ) t ζ
    (fun h=>paddedTestColumn1405 (hOrd h) (col (ordinaryIdx1405 h)))
    (fun j=>testColumn1405 (col (markedIdx1405 (ρ j))))
  change Function.Injective M.mulVec
  intro X₁ X₂ hEq
  let Z:Fin k×Fin l→ℂ:=X₁-X₂
  have hZ:M.mulVec Z=0 := by
    change M.mulVecLin (X₁-X₂)=0
    rw [map_sub]
    exact sub_eq_zero.mpr hEq
  let X:Fin k→Fin l→ℂ:=fun r x=>Z (r,x)
  have hCheck (j:Fin (D+2)) (i:Fin m):
      dotProduct (ζ i) (fun x=>∑ s:Fin (W j),t i^s.val*X (col j s) x)=0 := by
    by_cases hj:j.val<2
    · let a:Fin 2:=⟨j.val,hj⟩
      have hj':j=ordinaryIdx1405 a:=Fin.ext rfl
      rw [hj']
      have hh:=congrFun hZ (Sum.inl a,i)
      change (∑ r:Fin k×Fin l,
        (∑s:Fin e,t i^s.val*paddedTestColumn1405 (hOrd a) (col (ordinaryIdx1405 a)) s r.1)*ζ i r.2*Z r)=0 at hh
      simp_rw [paddedTestColumn_eval1405 (hOrd a)] at hh
      rw [testColumn_contraction1405] at hh
      exact hh
    · let a:Fin D:=⟨j.val-2,by have:=j.isLt;omega⟩
      let h:=ρ.symm a
      have hj':j=markedIdx1405 (ρ h) := by
        change j=markedIdx1405 (ρ (ρ.symm a))
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        change j.val=j.val-2+2
        omega
      rw [hj']
      have hh:=congrFun hZ (Sum.inr h,i)
      change (∑ r:Fin k×Fin l,
        (∑s:Fin (W (markedIdx1405 (ρ h))),t i^s.val*testColumn1405 (col (markedIdx1405 (ρ h))) s r.1)*ζ i r.2*Z r)=0 at hh
      rw [testColumn_contraction1405] at hh
      exact hh
  have hX:=hKill X hCheck
  apply sub_eq_zero.mp
  funext ⟨r,x⟩
  exact congrFun (congrFun hX r) x

#print axioms desired_rank_of_schedule1405
end
end RectangularH3.Four.V24
