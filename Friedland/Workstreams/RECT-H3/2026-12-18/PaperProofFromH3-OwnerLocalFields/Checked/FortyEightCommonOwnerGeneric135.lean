import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finsupp.Encodable

/-! One first-mark tuple works on an arbitrary nonempty complex open and
for all disjoint owner and evaluation coordinate sets at once. -/
namespace RectangularH3.FortyEight
open Set Topology
variable {σ : Type*}

theorem complex_eval_dense135 (p : MvPolynomial σ ℂ) (hp : p ≠ 0) :
    Dense {z : σ → ℂ | MvPolynomial.eval z p ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U hu ⟨z,hz⟩
  have hn := hu.mem_nhds hz
  rw [nhds_pi, Filter.mem_pi] at hn
  obtain ⟨J,_,D,hD,huD⟩ := hn
  by_contra he
  apply hp
  apply MvPolynomial.funext_set D (fun i => infinite_of_mem_nhds (z i) (hD i))
  intro y hy
  rw [map_zero]
  by_contra hne
  exact he ⟨y,huD (fun i _ => hy i (Set.mem_univ _)),hne⟩

theorem rational_generic_dense135 [Finite σ] :
    Dense {z : σ → ℂ | AlgebraicIndependent ℚ z} := by
  let := Fintype.ofFinite σ
  let : Countable (MvPolynomial σ ℚ) :=
    Function.Injective.countable (f := fun p : MvPolynomial σ ℚ => AddMonoidAlgebra.coeff p)
      (fun p q h => by cases p; cases q; congr)
  let F := {p : MvPolynomial σ ℚ // p ≠ 0}
  let U (p : F) : Set (σ → ℂ) :=
    {z | MvPolynomial.eval z (MvPolynomial.map (algebraMap ℚ ℂ) p.val) ≠ 0}
  have hU (p : F) : IsOpen (U p) :=
    isOpen_ne.preimage (MvPolynomial.continuous_eval _)
  have hd (p : F) : Dense (U p) := by
    apply complex_eval_dense135
    intro h
    exact p.property ((MvPolynomial.map_injective _
      (algebraMap ℚ ℂ).injective) (h.trans (map_zero _).symm))
  apply (dense_iInter_of_isOpen hU hd).mono
  intro z hz
  rw [Set.mem_iInter] at hz
  rw [Set.mem_ofPred_eq, algebraicIndependent_iff]
  intro p hp
  by_contra hne
  exact hz ⟨p,hne⟩ (by
    change MvPolynomial.eval z (MvPolynomial.map (algebraMap ℚ ℂ) p) = 0
    rwa [MvPolynomial.eval_map, ← MvPolynomial.aeval_def])

theorem one_common_owner_configuration135 [Finite σ]
    (U : Set (σ → ℂ)) (hU : IsOpen U) (hn : U.Nonempty) :
    ∃ z ∈ U, ∀ s t : Set σ, Disjoint s t →
      AlgebraicIndependent (Algebra.adjoin ℚ (z '' s)) (fun i : t => z i.val) := by
  obtain ⟨z,hzU,hz⟩ := dense_iff_inter_open.mp
    (rational_generic_dense135 (σ := σ)) U hU hn
  exact ⟨z,hzU,fun _ _ h => hz.adjoin_of_disjoint h⟩

#print axioms one_common_owner_configuration135
end RectangularH3.FortyEight
