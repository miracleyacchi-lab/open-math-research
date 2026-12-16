import GridBase

/-!
# Simultaneous nonempty polynomial rank charts

This formalizes the intersection step for genuine witnesses on the SAME
raw parameter space. The local specializations proving that each rank
test succeeds need not agree; the resulting specialization does.
-/

namespace RectangularH3.Packet

open MvPolynomial

variable {σ : Type*}

/-- A predicate holding on a demonstrably nonempty principal open. -/
def Chart (A : (σ → ℂ) → Prop) : Prop :=
  ∃ P : MvPolynomial σ ℂ, P ≠ 0 ∧ ∀ x, eval x P ≠ 0 → A x

theorem Chart.ex {A : (σ → ℂ) → Prop} (h : Chart A) : ∃ x, A x := by
  obtain ⟨P,hP,hA⟩ := h
  obtain ⟨x,hx⟩ := ResearchVerification.Friedland.BoundedGrid.Grid.nonvanishing
    P P.totalDegree hP le_rfl
  exact ⟨_,hA _ hx⟩

theorem Chart.mono {A B : (σ → ℂ) → Prop} (h : Chart A) (hab : ∀ x, A x → B x) :
    Chart B := by
  obtain ⟨P,hP,hA⟩ := h
  exact ⟨P,hP,fun x hx => hab x (hA _ hx)⟩

theorem Chart.pair {A B : (σ → ℂ) → Prop} (ha : Chart A) (hb : Chart B) :
    Chart (fun x => A x ∧ B x) := by
  obtain ⟨P,hP,hA⟩ := ha
  obtain ⟨Q,hQ,hB⟩ := hb
  refine ⟨P*Q,mul_ne_zero hP hQ,fun x hx => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  exact ⟨hA x hx.1,hB x hx.2⟩

/-- Finite open conditions established at different sets of coordinates
can be imposed on a common list without a genericity axiom. -/
theorem Chart.all {ι : Type*} [Fintype ι] {A : ι → (σ → ℂ) → Prop}
    (h : ∀ i, Chart (A i)) : Chart (fun x => ∀ i, A i x) := by
  classical
  unfold Chart at h
  choose P hP hA using h
  refine ⟨∏ i, P i, Finset.prod_ne_zero_iff.mpr fun i _ => hP i, fun x hx i => ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hx
  exact hA i x (hx i (Finset.mem_univ i))

/-- A rectangular polynomial matrix of arbitrary degree has full-rank
locus containing a principal open whenever there is one witness. -/
theorem chart_surjective {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial σ ℂ)) (x₀ : σ → ℂ)
    (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    Chart (fun x => Function.Surjective (M.map (eval x)).mulVec) := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let L := M * B.map (C : ℂ →+* MvPolynomial σ ℂ)
  have hs (x : σ → ℂ) : eval x L.det = (M.map (eval x)*B).det := by
    have hb : (B.map (C : ℂ →+* MvPolynomial σ ℂ)).map (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show L = _ from rfl,Matrix.map_mul,hb]
  have h₁ : eval x₀ L.det = 1 := by rw [hs,hB,Matrix.det_one]
  have hn : L.det ≠ 0 := by intro h; rw [h,map_zero] at h₁; exact zero_ne_one h₁
  refine ⟨L.det,hn,fun x hx => ?_⟩
  rw [hs] at hx
  have hsur : Function.Surjective (M.map (eval x)*B).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
  intro y
  obtain ⟨u,hu⟩ := hsur y
  exact ⟨B.mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩

/-- Fully heterogeneous simultaneous rank test. Each receiving slot can
use a different number of source and target coordinates. -/
theorem simultaneous_ranks {ι : Type*} [Fintype ι] {I J : ι → Type*}
    [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    (M : ∀ i, Matrix (I i) (J i) (MvPolynomial σ ℂ))
    (h : ∀ i, ∃ x : σ → ℂ, Function.Surjective ((M i).map (eval x)).mulVec) :
    ∃ x : σ → ℂ, ∀ i, Function.Surjective ((M i).map (eval x)).mulVec := by
  refine Chart.ex (Chart.all ?_)
  intro i
  obtain ⟨x,hx⟩ := h i
  exact chart_surjective (M i) x hx

#print axioms Chart.all
#print axioms chart_surjective
#print axioms simultaneous_ranks

end RectangularH3.Packet
