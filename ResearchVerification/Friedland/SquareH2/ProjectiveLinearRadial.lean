import ResearchVerification.Friedland.MultiRadialIncidence

/-! Generic projective charts for an actual linear family of tensors.
A family with N coefficients has N-1 projective parameters, even
when its tensors are constrained by own marks. The intrinsic minrank
premise is imposed only on the nonzero residual tensors, not on
every member of the linear space. This permits a common-open
injection result on a fixed selected subspace of dimension <=dE. -/

namespace ResearchVerification.Friedland.SquareH2.ProjectiveLinearRadial

open MvPolynomial MultiRadialPairCharts
open scoped BigOperators

variable {K J C R : Type} {d : ℕ}

abbrev Coeff (K J C : Type) (d : ℕ) := K → Fin d → J → C → ℂ
abbrev Param (q : K) := {k : K // k ≠ q}

noncomputable def coord (q k : K) : MvPolynomial (Param q) ℂ := by
  classical
  exact if h : k ≠ q then X ⟨k,h⟩ else 1

noncomputable def value [Fintype K] (B : Coeff K J C d)
    (f : K → ℂ) (l : Fin d) (i : J) (j : C) : ℂ :=
  ∑ k,f k*B k l i j

noncomputable def chart [Fintype K] (B : Coeff K J C d) (q : K) :
    Family (Param q) J C d :=
  fun l i j => ∑ k,coord q k*MvPolynomial.C (B k l i j)

theorem coord_eval (f : K → ℂ) (q : K) (hq : f q ≠ 0) (k : K) :
    eval (fun a : Param q => f a.val/f q) (coord q k)=f k/f q := by
  classical
  by_cases h : k=q
  · subst k
    simp [coord,hq]
  · simp [coord,h]

theorem chart_eval [Fintype K] (B : Coeff K J C d)
    (f : K → ℂ) (q : K) (hq : f q ≠ 0) :
    evalFamily (chart B q) (fun a : Param q => f a.val/f q)=
      fun l i j => (f q)⁻¹*value B f l i j := by
  funext l i j
  simp only [evalFamily,chart,map_sum,map_mul,eval_C,coord_eval f q hq,
    value,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem scale_minrank [Fintype J]
    (F : Fin d → J → C → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hf : MultiRadialSelection.Minrank F) :
    MultiRadialSelection.Minrank (fun l i j => c*F l i j) := by
  intro a ha
  have he : MultiRadialSelection.combination (fun l i j => c*F l i j) a =
      c • MultiRadialSelection.combination F a := by
    ext j i
    change (∑ l,a l*(c*F l i j))=c*(∑ l,a l*F l i j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [he,Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero hc)]
  exact hf a ha

theorem scale_radial [Fintype J] [Fintype C]
    (F : Fin d → J → C → ℂ) (c : ℂ) (y : J → ℂ) (z : C → ℂ)
    (h : (MultiRadialSelection.rows F y).mulVec z=0) :
    (MultiRadialSelection.rows (fun l i j => c*F l i j) y).mulVec z=0 := by
  have he : MultiRadialSelection.rows (fun l i j => c*F l i j) y =
      c • MultiRadialSelection.rows F y := by
    ext l j
    change (∑ i,c*F l i j*y i)=c*(∑ i,F l i j*y i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he,Matrix.smul_mulVec,h,smul_zero]

open scoped Classical in
theorem param_card [Fintype K] (q : K) :
    Fintype.card (Param q)=Fintype.card K-1 := by
  change Fintype.card {k : K // k ≠ q}=_
  rw [Fintype.card_subtype_compl (fun k : K => k=q),Fintype.card_subtype_eq]

/-- The projective bad coefficient locus is excluded by one common
nonzero polynomial on the E actual radial factor pairs. N=dE is
allowed because the common scale has been removed. -/
theorem projective_open [Fintype K] [Fintype J] [Fintype C] [Fintype R]
    (B : Coeff K J C d)
    (hJ : d ≤ Fintype.card J) (hC : d ≤ Fintype.card C)
    (hN : Fintype.card K ≤ Fintype.card R*d) :
    ∃ Q : MvPolynomial (R × (J ⊕ C)) ℂ,Q ≠ 0 ∧
      ∀ (v : R × (J ⊕ C) → ℂ),eval v Q ≠ 0 →
        ∀ f : K → ℂ,MultiRadialSelection.Minrank (value B f) →
          (∀ r,(MultiRadialSelection.rows (value B f)
            (fun i => v (r,.inl i))).mulVec (fun j => v (r,.inr j))=0) →
          f=0 := by
  classical
  have hb (q : K) : Fintype.card (Param q)<Fintype.card R*d := by
    rw [param_card]
    have hpos : 0<Fintype.card K := Fintype.card_pos_iff.mpr ⟨q⟩
    omega
  choose P hP hbad using fun q : K =>
    MultiRadialIncidence.multi_radial_relation (R:=R) (chart B q) hJ hC (hb q)
  refine ⟨∏ q,P q,Finset.prod_ne_zero_iff.mpr (fun q _ => hP q),?_⟩
  intro v hv f hmin hrad
  rw [map_prod] at hv
  by_contra hf
  have hex : ∃ q,f q ≠ 0 := by
    by_contra! H
    exact hf (funext H)
  obtain ⟨q,hq⟩ := hex
  let u : Param q → ℂ := fun a => f a.val/f q
  have he := chart_eval B f q hq
  have hm : MultiRadialSelection.Minrank (evalFamily (chart B q) u) := by
    change MultiRadialSelection.Minrank (evalFamily (chart B q)
      (fun a : Param q => f a.val/f q))
    rw [he]
    exact scale_minrank _ _ (inv_ne_zero hq) hmin
  have hr (r : R) : (MultiRadialSelection.rows (evalFamily (chart B q) u)
      (fun i => v (r,.inl i))).mulVec (fun j => v (r,.inr j))=0 := by
    change (MultiRadialSelection.rows
      (evalFamily (chart B q) (fun a : Param q => f a.val/f q))
      (fun i => v (r,.inl i))).mulVec (fun j => v (r,.inr j))=0
    rw [he]
    exact scale_radial _ _ _ _ (hrad r)
  exact (Finset.prod_ne_zero_iff.mp hv q (Finset.mem_univ q))
    (hbad q u v hm hr)

#print axioms chart_eval
#print axioms projective_open

end ResearchVerification.Friedland.SquareH2.ProjectiveLinearRadial
