import Mathlib

/-! Polynomial charts for projectivized matrix rank strata. Choose an
actual basis of rows, use identity coefficients on the selected rows,
and normalize one nonzero entry of the basis matrix. The parameter
count is h*(m+n-h)-1 for matrices of exact nonzero rank h. -/

namespace ResearchVerification.Friedland.RowRankCharts

open scoped BigOperators
open Module MvPolynomial

variable {J C : Type}

section Factor

variable [Fintype J] [Fintype C]

open scoped Classical in
/-- A genuine rank-size row basis with its identity rows. -/
theorem row_factor (M : Matrix J C ℂ) :
    ∃ (e : Fin M.rank ↪ J) (A : J → Fin M.rank → ℂ)
      (B : Fin M.rank → C → ℂ),
      (∀ i j, M i j=∑ l,A i l*B l j) ∧
      (∀ l k, A (e l) k=if l=k then 1 else 0) ∧
      (∀ l j,B l j=M (e l) j) := by
  obtain ⟨K,e,he,hspan,hli⟩ := exists_linearIndependent' ℂ (fun i : J => M i)
  let : Finite K := Finite.of_injective e he
  let : Fintype K := Fintype.ofFinite K
  let S := Submodule.span ℂ (Set.range ((fun i : J => M i) ∘ e))
  let b : Module.Basis K ℂ S := Module.Basis.span hli
  have hmem (i : J) : M i ∈ S := by
    change M i ∈ Submodule.span ℂ (Set.range ((fun i : J => M i) ∘ e))
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self i)
  let v (i : J) : S := ⟨M i,hmem i⟩
  let A₀ (i : J) (k : K) := b.repr (v i) k
  have hcard : Fintype.card K=M.rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    change Fintype.card K=Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i : J => M i)))
    rw [← hspan]
    exact (finrank_eq_card_basis b).symm
  have hfac (i : J) (j : C) : M i j=∑ l : K,A₀ i l*M (e l) j := by
    let ev : S →ₗ[ℂ] ℂ := (LinearMap.proj j).comp S.subtype
    have H := congrArg ev (b.sum_repr (v i))
    simp only [map_sum,map_smul,smul_eq_mul] at H
    have hb (l : K) : ev (b l)=M (e l) j := by
      change ((b l : S) : C → ℂ) j=M (e l) j
      rw [show b=Module.Basis.span hli from rfl,Module.Basis.coe_span_apply]
      rfl
    simp_rw [hb] at H
    exact H.symm
  have hA (l k : K) : A₀ (e l) k=if l=k then 1 else 0 := by
    have H : v (e l)=b l := by
      apply Subtype.ext
      change M (e l)=((b l : S) : C → ℂ)
      rw [show b=Module.Basis.span hli from rfl,Module.Basis.coe_span_apply]
      rfl
    change b.repr (v (e l)) k=_
    rw [H,b.repr_self_apply]
  let f : Fin M.rank ≃ K := Fintype.equivOfCardEq (by simp [hcard])
  let E : Fin M.rank ↪ J := ⟨e ∘ f,he.comp f.injective⟩
  refine ⟨E,fun i k => A₀ i (f k),fun k j => M (E k) j,?_ ,?_ ,fun _ _ => rfl⟩
  · intro i j
    exact (hfac i j).trans (f.sum_comp (fun l => A₀ i l*M (e l) j)).symm
  · intro l k
    simpa [E,f.injective.eq_iff] using hA (f l) (f k)

end Factor

abbrev Outside {h : ℕ} (e : Fin h ↪ J) := {i : J // i ∉ Set.range e}

abbrev Param {h : ℕ} (e : Fin h ↪ J) (q : Fin h × C) :=
  (Outside e × Fin h) ⊕ {p : Fin h × C // p ≠ q}

noncomputable def first {h : ℕ} (e : Fin h ↪ J) (q : Fin h × C)
    (i : J) (l : Fin h) : MvPolynomial (Param e q) ℂ := by
  classical
  exact if hi : i ∈ Set.range e then
    MvPolynomial.C (if Classical.choose hi=l then 1 else 0)
  else X (.inl (⟨i,hi⟩,l))

noncomputable def second {h : ℕ} (e : Fin h ↪ J) (q : Fin h × C)
    (l : Fin h) (j : C) : MvPolynomial (Param e q) ℂ := by
  classical
  exact if hp : (l,j) ≠ q then X (.inr ⟨(l,j),hp⟩) else 1

noncomputable def chart {h : ℕ} (e : Fin h ↪ J) (q : Fin h × C)
    (i : J) (j : C) : MvPolynomial (Param e q) ℂ :=
  ∑ l,first e q i l*second e q l j

open scoped Classical in
/-- Exact number of variables; the normalization removes one entry
from the otherwise free basis rows. -/
theorem card_param [Fintype J] [Fintype C] {h : ℕ}
    (e : Fin h ↪ J) (q : Fin h × C) :
    Fintype.card (Param e q) =
      (Fintype.card J-h)*h+(h*Fintype.card C-1) := by
  have h₁ : Fintype.card (Outside e)=Fintype.card J-h := by
    rw [Fintype.card_subtype_compl (fun i : J => i ∈ Set.range e)]
    have H := Fintype.card_congr (Equiv.ofInjective e e.injective)
    rw [Fintype.card_fin] at H
    rw [← H]
  have h₂ : Fintype.card {p : Fin h × C // p ≠ q}=h*Fintype.card C-1 := by
    rw [Fintype.card_subtype_compl (fun p : Fin h × C => p=q),Fintype.card_subtype_eq]
    simp
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,h₁,h₂]

/-- A matrix with a genuine identity-row factorization is represented
by the chart after division by its chosen nonzero basis entry. -/
theorem chart_of_factor {h : ℕ} (M : Matrix J C ℂ)
    (e : Fin h ↪ J) (A : J → Fin h → ℂ) (B : Fin h → C → ℂ)
    (hfac : ∀ i j,M i j=∑ l,A i l*B l j)
    (hA : ∀ l k,A (e l) k=if l=k then 1 else 0)
    (q : Fin h × C) (hq : B q.1 q.2 ≠ 0) :
    ∃ x : Param e q → ℂ, ∀ i j,eval x (chart e q i j)=M i j/B q.1 q.2 := by
  classical
  let x : Param e q → ℂ
    | .inl (i,l) => A i.val l
    | .inr p => B p.val.1 p.val.2/B q.1 q.2
  have ha (i : J) (l : Fin h) : eval x (first e q i l)=A i l := by
    by_cases hi : i ∈ Set.range e
    · have H := hA (Classical.choose hi) l
      rw [Classical.choose_spec hi] at H
      simp [first,hi,H]
    · simp [first,hi,x]
  have hb (l : Fin h) (j : C) : eval x (second e q l j)=B l j/B q.1 q.2 := by
    by_cases he : (l,j)=q
    · have hl : l=q.1 := congrArg Prod.fst he
      have hj : j=q.2 := congrArg Prod.snd he
      simp [second,hl,hj,hq]
    · simp [second,he,x]
  refine ⟨x,?_⟩
  intro i j
  simp only [chart,map_sum,map_mul,ha,hb]
  rw [hfac,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Every nonzero matrix of exact rank h belongs projectively to one
of the finite family of these actual polynomial charts. -/
theorem covers_nonzero [Fintype J] [Fintype C] (M : Matrix J C ℂ) (hM : M ≠ 0) :
    ∃ (e : Fin M.rank ↪ J) (q : Fin M.rank × C) (scale : ℂ),
      scale ≠ 0 ∧ ∃ x : Param e q → ℂ, ∀ i j,eval x (chart e q i j)=M i j/scale := by
  classical
  obtain ⟨e,A,B,hfac,hA,_⟩ := row_factor M
  have hB : ∃ l j,B l j ≠ 0 := by
    by_contra! h
    apply hM
    ext i j
    rw [hfac]
    simp [h]
  obtain ⟨l,j,hj⟩ := hB
  exact ⟨e,(l,j),B l j,hj,chart_of_factor M e A B hfac hA (l,j) hj⟩

#print axioms row_factor
#print axioms card_param
#print axioms covers_nonzero

end ResearchVerification.Friedland.RowRankCharts
