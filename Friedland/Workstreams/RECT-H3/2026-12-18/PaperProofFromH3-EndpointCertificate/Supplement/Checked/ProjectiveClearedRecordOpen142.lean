import ProjectiveH3ContactArithmetic141
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Polynomial openness of a rational physical record with one genuine
common denominator. This guards the nonvanishing of each arbitrary
record polynomial, including charts obtained from matrix adjugates. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial MvPolynomial
noncomputable section
variable {K D I A B C : Type*} [Field K]

private theorem eval_subst_record142 (p : MvPolynomial D K) (q : D → K[X]) (t : K) :
    (eval₂Hom Polynomial.C q p).eval t = MvPolynomial.eval (fun i => (q i).eval t) p := by
  change (Polynomial.evalRingHom t) (p.eval₂ Polynomial.C q) = _
  rw [eval₂_comp_left]
  have h : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
    ext z
    exact Polynomial.eval_C
  rw [h]
  rfl

private theorem eval_homogeneous_scale142 {p : MvPolynomial D K} {n : ℕ}
    (h : p.IsHomogeneous n) (w : K) (q : D → K) :
    MvPolynomial.eval (fun i => w*q i) p = w^n * MvPolynomial.eval q p := by
  classical
  rw [MvPolynomial.eval_eq,MvPolynomial.eval_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    ← h.degree_eq_sum_deg_support hr]
  ring

def clearRecordEval142 (p : MvPolynomial D K) (q : D → K[X]) (den : K[X]) : K[X] :=
  ∑ n ∈ Finset.range (p.totalDegree+1),
    den^(p.totalDegree-n) * eval₂Hom Polynomial.C q (homogeneousComponent n p)

theorem eval_clearRecord142 (p : MvPolynomial D K) (q : D → K[X]) (den : K[X])
    (t : K) (hd : den.eval t≠0) :
    (clearRecordEval142 p q den).eval t =
      (den.eval t)^p.totalDegree *
        MvPolynomial.eval (fun i => (den.eval t)⁻¹*(q i).eval t) p := by
  classical
  have hsum (v : D → K) : MvPolynomial.eval v p =
      ∑ n ∈ Finset.range (p.totalDegree+1), MvPolynomial.eval v (homogeneousComponent n p) := by
    rw [← map_sum,sum_homogeneousComponent]
  rw [hsum,Finset.mul_sum]
  change (Polynomial.evalRingHom t) (clearRecordEval142 p q den) = _
  rw [clearRecordEval142,map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n≤p.totalDegree := by simpa using hn
  simp only [map_mul,map_pow,Polynomial.coe_evalRingHom,eval_subst_record142,
    eval_homogeneous_scale142 (homogeneousComponent_isHomogeneous _ _)]
  have hPow : (den.eval t)^p.totalDegree = (den.eval t)^(p.totalDegree-n)*(den.eval t)^n := by
    rw [← pow_add,Nat.sub_add_cancel hn']
  rw [hPow,inv_pow]
  field_simp

/-- The same denominator guards every coordinate. At the chosen physical
starting point it must be nonzero. Whenever it is nonzero the chart stays
valid and produces exactly the listed readout. -/
def ClearedPhysicalRecord142 (chart : MarkedState141 K I A B C → Prop)
    (ρ : MarkedState141 K I A B C → (D → K)) : Prop :=
  ∀ s : MarkedState141 K[X] I A B C, ∀ t₀ : K, chart (s.at t₀) →
    ∃ (den : K[X]) (num : D → K[X]), den.eval t₀≠0 ∧
      ∀ t, den.eval t≠0 → chart (s.at t) ∧
        ρ (s.at t) = fun i => (den.eval t)⁻¹*(num i).eval t

theorem cleared_physical_record_open142
    (chart : MarkedState141 K I A B C → Prop)
    (ρ : MarkedState141 K I A B C → (D → K))
    (h : ClearedPhysicalRecord142 chart ρ) (f : MvPolynomial D K) :
    PolyOpenTest141 (fun s => chart s ∧ MvPolynomial.eval (ρ s) f≠0) := by
  rintro s t₀ ⟨hc,hF⟩
  obtain ⟨den,num,hd,hRead⟩ := h s t₀ hc
  have h₀ : (clearRecordEval142 f num den).eval t₀≠0 := by
    rw [eval_clearRecord142 f num den t₀ hd,← (hRead t₀ hd).2]
    exact mul_ne_zero (pow_ne_zero _ hd) hF
  refine ⟨den*clearRecordEval142 f num den,by rw [Polynomial.eval_mul]; exact mul_ne_zero hd h₀,?_⟩
  intro t ht
  rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
  obtain ⟨hc',hRead'⟩ := hRead t ht.1
  refine ⟨hc',?_⟩
  have hC := ht.2
  rw [eval_clearRecord142 f num den t ht.1,← hRead',mul_ne_zero_iff] at hC
  exact hC.2

#print axioms cleared_physical_record_open142
end
end RectangularH3.Projective
