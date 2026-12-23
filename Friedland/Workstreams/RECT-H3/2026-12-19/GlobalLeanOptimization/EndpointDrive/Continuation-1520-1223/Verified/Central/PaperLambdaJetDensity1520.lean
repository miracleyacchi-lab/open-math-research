import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots

namespace RectangularH3.PaperPencil
open MvPolynomial

/-- At the single actual incidence base, select only the first nonzero
homogeneous component of an arbitrary test polynomial. No inverse-function
theorem or independent multiple actual curve choices are assumed. -/
theorem paper_lambda_first_jet_nonzero1520 {S : Type}
    (b : S→ℂ) (P : MvPolynomial S ℂ) (hP : P≠0) :
    ∃ w : S→ℂ, ∀ c : S→Polynomial ℂ,
      (∀ i,(c i).eval 0=b i) → (∀ i,(c i).coeff 1=w i) →
      eval₂Hom Polynomial.C c P≠0 := by
  classical
  let shift (v : S→ℂ) : MvPolynomial S ℂ →+* MvPolynomial S ℂ :=
    eval₂Hom C (fun i=>C (v i)+X i)
  let Q := shift b P
  have hv : (shift (fun i=> -b i)).comp (shift b)=RingHom.id _ := by
    ext i <;> simp [shift, add_left_comm, add_comm]
  have hQ : Q≠0 := by
    intro he
    have h := DFunLike.congr_fun hv P
    change shift (fun i=> -b i) (shift b P)=P at h
    rw [show shift b P=0 from he,map_zero] at h
    exact hP h.symm
  have hSupp : Q.support.Nonempty := by
    by_contra! h
    exact hQ (support_eq_empty.mp h)
  obtain ⟨a,ha,hmin⟩ := Q.support.exists_min_image (fun a=>a.degree) hSupp
  let n := a.degree
  let H := homogeneousComponent n Q
  have hH : H≠0 := by
    intro h
    have hc := congrArg (coeff a) h
    change coeff a (homogeneousComponent n Q)=coeff a 0 at hc
    rw [coeff_homogeneousComponent,if_pos rfl,coeff_zero] at hc
    exact (mem_support_iff.mp ha) hc
  obtain ⟨w,hw⟩ : ∃ w : S→ℂ, eval w H≠0 := by
    by_contra! he
    apply hH
    apply MvPolynomial.funext
    intro v
    rw [he,map_zero]
  refine ⟨w,?_⟩
  intro c hc hc1 hvan
  have he (i : S) : Polynomial.X ∣ (c i-Polynomial.C (b i)) := by
    apply Polynomial.X_dvd_iff.mpr
    rw [Polynomial.coeff_sub,Polynomial.coeff_C_zero,Polynomial.coeff_zero_eq_eval_zero,hc,sub_self]
  choose g hg using he
  have hgc (i : S) : c i=Polynomial.C (b i)+Polynomial.X*g i := by
    rw [←hg i]
    abel
  have hg0 (i : S) : (g i).eval 0=w i := by
    have h := congrArg (fun q : Polynomial ℂ=>q.coeff 1) (hg i)
    rw [Polynomial.coeff_sub,Polynomial.coeff_C_succ,sub_zero,Polynomial.coeff_X_mul,hc1,
      Polynomial.coeff_zero_eq_eval_zero] at h
    exact h.symm
  let read : MvPolynomial S ℂ→+* Polynomial ℂ :=
    eval₂Hom Polynomial.C (fun i=>Polynomial.X*g i)
  have hread : read.comp (shift b)=eval₂Hom Polynomial.C c := by
    ext i
    · simp [read,shift]
    · simp only [RingHom.comp_apply,shift,read,eval₂Hom_X',map_add,eval₂Hom_C,eval₂Hom_X',hgc]
  have hZero : read Q=0 := by
    have h := DFunLike.congr_fun hread P
    change read Q=eval₂Hom Polynomial.C c P at h
    exact h.trans hvan
  have hTerm (v : S→₀ℕ) (hv : v∈Q.support) :
      (read (monomial v (coeff v Q))).coeff n =
        if v.degree=n then coeff v Q * v.prod (fun i e=>w i^e) else 0 := by
    have hprod : v.prod (fun i e=>(Polynomial.X*g i)^e) =
        Polynomial.X^v.degree * v.prod (fun i e=>g i^e) := by
      simp only [Finsupp.prod,Finsupp.degree_apply,mul_pow,Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
    change (eval₂Hom Polynomial.C (fun i=>Polynomial.X*g i) (monomial v (coeff v Q))).coeff n=_
    rw [eval₂Hom_monomial,hprod,←mul_assoc,mul_comm (Polynomial.C (coeff v Q)),mul_assoc,
      Polynomial.coeff_X_pow_mul']
    by_cases h : v.degree=n
    · rw [if_pos h.le,if_pos h,show n-v.degree=0 from Nat.sub_eq_zero_of_le h.ge,
        Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,Polynomial.eval_C]
      congr 1
      change (Polynomial.evalRingHom 0) (∏ i∈v.support,g i^v i) = ∏ i∈v.support,w i^v i
      rw [map_prod]
      simp only [map_pow]
      apply Finset.prod_congr rfl
      intro i _
      exact congrArg (fun x : ℂ=>x^v i) (hg0 i)
    · have hn : n < v.degree := lt_of_le_of_ne (hmin v hv) (Ne.symm h)
      simp [h,not_le.mpr hn]
  have hR : read Q = ∑ v∈Q.support,read (monomial v (coeff v Q)) := by
    conv_lhs => rw [Q.as_sum]
    exact map_sum _ _ _
  have hC : (read Q).coeff n=eval w H := by
    rw [hR,Polynomial.finsetSum_coeff]
    simp only [H,homogeneousComponent_apply,map_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    rw [hTerm v hv]
    by_cases h : v.degree=n <;> simp [h,eval_monomial]
  rw [hZero,Polynomial.coeff_zero] at hC
  exact hw hC.symm

/-- Exactly the needed density implication for lambda curves through the
same incidence base: if every prescribed first jet is realized on one
infinite regular parameter subset, a nonzero polynomial cannot vanish
on all physical lambda records. -/
theorem paper_lambda_curve_reach1520 {S : Type}
    (R : Set (S→ℂ)) (b : S→ℂ)
    (hJet : ∀ w : S→ℂ, ∃ c : S→Polynomial ℂ, ∃ T : Set ℂ,
      T.Infinite ∧ (∀i,(c i).eval 0=b i) ∧
      (∀i,(c i).coeff 1=w i) ∧ ∀t∈T,(fun i=>(c i).eval t)∈R)
    (P : MvPolynomial S ℂ) (hP : P≠0) :
    ∃ v∈R, eval v P≠0 := by
  by_contra! hz
  obtain ⟨w,hw⟩ := paper_lambda_first_jet_nonzero1520 b P hP
  obtain ⟨c,T,hT,h0,h1,hmem⟩ := hJet w
  apply hw c h0 h1
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply hT.mono
  intro t ht
  have h := hz (fun i=>(c i).eval t) (hmem t ht)
  change (Polynomial.evalRingHom t) (eval₂Hom Polynomial.C c P)=0
  rw [MvPolynomial.map_eval₂Hom]
  rw [show (Polynomial.evalRingHom t).comp Polynomial.C=RingHom.id ℂ by ext; simp]
  exact h

#print axioms paper_lambda_first_jet_nonzero1520
#print axioms paper_lambda_curve_reach1520
end RectangularH3.PaperPencil
