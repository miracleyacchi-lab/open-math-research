import EvenDivisorPaperMoment1302
import EvenDivisorPowerVelocity1302
namespace RectangularH3.EvenDivisor
open scoped BigOperators

/-- Sum over the actual source block inside the full labelled tensor
configuration. Zero extension keeps the other physical marks inactive. -/
theorem paper_extend_sum1302 {m r : ℕ} (J : Fin m ↪ Fin r)
    (v : Fin m→ℂ) (f : Fin r→ℂ) :
    (∑ j,Function.extend J v (fun _=>0) j*f j)=
      ∑ l,v l*f (J l) := by
  classical
  calc
    _=∑ j ∈ Finset.univ.image J,Function.extend J v (fun _=>0) j*f j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hn
      have h : ¬∃ l,J l=j := by simpa using hn
      rw [Function.extend_apply' _ _ _ h,zero_mul]
    _=_ := by
      rw [Finset.sum_image J.injective.injOn]
      simp only [J.injective.extend_apply]

/-- Actual Eq.(24) for a partial receiving component, with the source block
embedded in the full original labels. It supplies the paper P_s mark
coefficient as a genuine conormal equation, not a new projection row. -/
theorem paper_partial_physical1302 {a b c r m : ℕ}
    (J : Fin m ↪ Fin r) (t : Fin r→ℂ) (w : Fin m→Fin m→ℂ)
    (row : Fin b→Fin m) (mark : Fin m)
    (hdis : ∀ v,row v≠mark)
    (ht : Function.Injective (t∘J))
    (hw : ∀ a : Fin m, ∀ s h : ℕ,s<m→h≤a.val→
      (∑ l,(t∘J) l^h*paperP1302 (t∘J) s ((t∘J) l)*w a l)=
        if s+h=a.val then 1 else 0)
    (e1 e2 e : Fin a→ℂ)
    (x : Fin r→Fin a→ℂ) (y : Fin r→Fin b→ℂ) (z : Fin r→Fin c→ℂ)
    (hy : ∀ l v,y (J l) v=paperP1302 (t∘J) (row v).val (t (J l)))
    (hx : ∀ l u,x (J l) u=e1 u+t (J l)*e2 u)
    (i : Fin m) (n : ℕ) (hn:n-1≤mark.val)
    (lam : ℂ) (hlam:lam≠0)
    (F : (TensorIndex a b c→ℂ) →ₗ[ℂ] ℂ)
    (hOrd : F (fun (u,v,k)=>e u*y (J i) v*z (J i) k)=0)
    (hTan : F ((tangentMatrix (fun j u=>x j u+lam*(t j^n*e u)) y z).mulVec
      (evenDivisorDependency1225 t (Function.extend J (w mark) (fun _=>0)) e2 y z (J i)))=0) :
    F (fun (u,v,k)=>e u*
      (if (row v).val≤mark.val ∧ mark.val-(row v).val<n
       then t (J i)^(n-1-(mark.val-(row v).val)) else 0)*z (J i) k)=0 := by
  classical
  let W : Fin r→ℂ := Function.extend J (w mark) (fun _=>0)
  have hsupp (j : Fin r) (h : W j≠0) : ∃ l,J l=j := by
    by_contra hh
    exact h (Function.extend_apply' _ _ _ hh)
  have hY (v : Fin b) : (∑ j,W j*y j v)=0 := by
    rw [paper_extend_sum1302 J (w mark) (fun j=>y j v)]
    have hh:=hw mark (row v).val 0 (row v).isLt (Nat.zero_le _)
    have hh' : (row v).val≠mark.val := fun h=>hdis v (Fin.ext h)
    simp only [pow_zero,one_mul,add_zero,if_neg hh'] at hh
    simpa [hy,Function.comp_apply,mul_comm] using hh
  have hTan' := even_divisor_power_conormal1302 t W e1 e2 e x y z (J i) n
    (hx i) (by intro j h u; obtain ⟨l,rfl⟩:=hsupp j h; exact hx l u)
    (by intro j hj hwj; obtain ⟨l,rfl⟩:=hsupp j hwj
        intro h
        exact hj (congrArg J (ht h)))
    hY lam hlam F hOrd hTan
  have hr (v : Fin b) :
      (∑ j,evenDivisorCompletedPower1302 t (J i) j n*W j*y j v)=
      if (row v).val≤mark.val ∧ mark.val-(row v).val<n
       then t (J i)^(n-1-(mark.val-(row v).val)) else 0 := by
    have hsum : (∑ j,evenDivisorCompletedPower1302 t (J i) j n*W j*y j v)=
        ∑ j,W j*(evenDivisorCompletedPower1302 t (J i) j n*y j v) := by
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsum,paper_extend_sum1302 J (w mark)]
    have hh:=paper_divided_moment1302 (t∘J) w hw mark (row v).val n (row v).isLt hn i
    simp only [Function.comp_apply] at hh
    rw [←hh]
    apply Finset.sum_congr rfl
    intro l _
    rw [hy]
    unfold evenDivisorCompletedPower1302
    ring
  convert hTan' using 1
  congr 1
  funext ⟨u,v,k⟩
  change e u*(if (row v).val≤mark.val ∧ mark.val-(row v).val<n then t (J i)^(n-1-(mark.val-(row v).val)) else 0)*z (J i) k =
    e u*(∑ j,evenDivisorCompletedPower1302 t (J i) j n*W j*y j v)*z (J i) k
  rw [hr v]

#print axioms paper_partial_physical1302
end RectangularH3.EvenDivisor
