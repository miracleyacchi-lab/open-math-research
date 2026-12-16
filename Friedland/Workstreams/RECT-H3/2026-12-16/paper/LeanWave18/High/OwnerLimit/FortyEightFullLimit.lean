import FortyEightClosedIncidence
import ContactOpen

/-! Passing simultaneous full-spark incidence to every complex specialization.
Neither the discrete defect profile, the outside labels, the plane, nor the
coefficient matrix is required to be constant over a principal open. -/
namespace RectangularH3.FortyEight
open Module Topology
variable {σ I : Type*} {a b r N ρ : ℕ}

theorem complex_generic_dense {P : (σ → ℂ) → Prop} (h : Contact.Generic P) :
    Dense {z | P z} := by
  obtain ⟨f,hf,hP⟩ := h
  apply dense_iff_inter_open.mpr
  rintro U hu ⟨z,hz⟩
  have hn := hu.mem_nhds hz
  rw [nhds_pi, Filter.mem_pi] at hn
  obtain ⟨J,_,D,hD,huD⟩ := hn
  by_contra he
  apply hf
  apply MvPolynomial.funext_set D (fun i => infinite_of_mem_nhds (z i) (hD i))
  intro y hy
  rw [map_zero]
  by_contra hne
  exact he ⟨y,huD (fun i _ => hy i (Set.mem_univ _)),hP y hne⟩

def FullIncidence (d ρ : ℕ) (budget : ℝ)
    (w : Fin r → Fin b → Fin a → ℂ) (x : Fin N → Fin a → ℂ) : Prop :=
  0 < ρ ∧ ρ ≤ N ∧
  ∃ (S : Submodule ℂ (Fin b → Fin a → ℂ)) (A : Matrix (Fin N) (Fin ρ) ℂ),
    finrank ℂ S = d ∧ (∀ t, w t ∈ S) ∧ (∀ t, minorDet A t ≠ 0) ∧
      (finrank ℂ (incidence S x A) : ℝ) ≤ budget

theorem full_to_balanced {d : ℕ} {budget : ℝ}
    {w : Fin r → Fin b → Fin a → ℂ} {x : Fin N → Fin a → ℂ}
    (h : FullIncidence d ρ budget w x) : BalancedIncidence d ρ budget w x := by
  obtain ⟨hr,hn,S,A,hd,hw,hu,hi⟩ := h
  obtain ⟨A',hm,hb,hinc⟩ := bounded_balance_incidence S x A hr hn hu
  exact ⟨S,A',hd,hw,hm,hb,(Nat.cast_le.mpr hinc).trans hi⟩

/-- A finite collection of profiles can be specialized as a union of
closed loci; we never assert that one profile persists everywhere. -/
theorem full_limit [Finite I] (d N ρ : I → ℕ) (budget : I → ℝ)
    (w : (σ → ℂ) → Fin r → Fin b → Fin a → ℂ)
    (x : ∀ i, (σ → ℂ) → Fin (N i) → Fin a → ℂ)
    (hw : ∀ i j k, Continuous fun u => w u i j k)
    (hx : ∀ i j k, Continuous fun u => x i u j k)
    (hg : Contact.Generic (fun u => ∃ i, FullIncidence (d i) (ρ i) (budget i) (w u) (x i u)))
    (z : σ → ℂ) :
    ∃ i, 0 < ρ i ∧ ρ i ≤ N i ∧ BalancedIncidence (d i) (ρ i) (budget i) (w z) (x i z) := by
  have hc : IsClosed {u | ∃ i, 0 < ρ i ∧ ρ i ≤ N i ∧
      BalancedIncidence (d i) (ρ i) (budget i) (w u) (x i u)} := by
    rw [Set.ofPred_exists]
    apply isClosed_iUnion_of_finite
    intro i
    rw [Set.ofPred_and,Set.ofPred_and]
    exact isClosed_const.inter (isClosed_const.inter
      (balanced_incidence_closed _ _ _ _ _ hw (hx i)))
  apply closure_minimal _ hc (complex_generic_dense hg z)
  rintro u ⟨i,hi⟩
  exact ⟨i,hi.1,hi.2.1,full_to_balanced hi⟩

#print axioms complex_generic_dense
#print axioms full_to_balanced
#print axioms full_limit
end RectangularH3.FortyEight
