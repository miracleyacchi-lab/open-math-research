import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic

/-!
# Common specialization of actual rows

A vector in `limitRows S` is the limit of a section which belongs to the
single family of spaces `S t` for all sufficiently small nonzero `t`.
Sections for different vectors may differ; the family may not. Crossing,
division and cancellation are carried out *before* taking each limit.
-/
namespace RectangularH3.Packet

open Filter Topology

noncomputable section

variable {I : Type*}

/-- No uniformity in the choice of section is built into this definition. -/
def limitRows (S : ℂ → Submodule ℂ (I → ℂ)) : Submodule ℂ (I → ℂ) where
  carrier := {v | ∃ f : ℂ → I → ℂ, Tendsto f (𝓝[≠] 0) (𝓝 v) ∧
                  ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t ∈ S t}
  zero_mem' := ⟨fun _ => 0, tendsto_const_nhds, Eventually.of_forall fun t => (S t).zero_mem⟩
  add_mem' := by
    rintro v w ⟨f,hf,hS⟩ ⟨g,hg,hT⟩
    refine ⟨fun t => f t + g t, hf.add hg, ?_⟩
    exact (hS.and hT).mono fun t h => (S t).add_mem h.1 h.2
  smul_mem' := by
    rintro c v ⟨f,hf,hS⟩
    exact ⟨fun t => c • f t, hf.const_smul c, hS.mono fun t h => (S t).smul_mem c h⟩

theorem punctured_ne_zero : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 :=
  self_mem_nhdsWithin

theorem punctured_tendsto : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

/-- A constant row (possibly obtained by singular rescaling) survives. -/
theorem constant_mem {S : ℂ → Submodule ℂ (I → ℂ)} {v : I → ℂ}
    (h : ∀ t : ℂ, t ≠ 0 → v ∈ S t) : v ∈ limitRows S :=
  ⟨fun _ => v, tendsto_const_nhds, punctured_ne_zero.mono h⟩

/-- The initial row of a pencil survives. -/
theorem leading_mem {S : ℂ → Submodule ℂ (I → ℂ)} {v w : I → ℂ}
    (h : ∀ t : ℂ, t ≠ 0 → v + t • w ∈ S t) : v ∈ limitRows S := by
  refine ⟨fun t => v + t • w, ?_, punctured_ne_zero.mono h⟩
  have h₀ : Tendsto (fun t : ℂ => v + t • w) (𝓝[≠] 0) (𝓝 (v + (0 : ℂ) • w)) :=
    tendsto_const_nhds.add (punctured_tendsto.smul tendsto_const_nhds)
  simpa only [zero_smul,add_zero] using h₀

/-- If the leading row can actually be removed, the next coefficient
survives; this is a division in the row space at nonzero t. -/
theorem cancellation_mem {S : ℂ → Submodule ℂ (I → ℂ)} {v w : I → ℂ}
    (h : ∀ t : ℂ, t ≠ 0 → v + t • w ∈ S t)
    (hbase : ∀ t : ℂ, t ≠ 0 → v ∈ S t) : w ∈ limitRows S := by
  refine constant_mem fun t ht => ?_
  have h₁ := (S t).sub_mem (h t ht) (hbase t ht)
  rw [add_sub_cancel_left] at h₁
  simpa only [inv_smul_smul₀ ht] using (S t).smul_mem t⁻¹ h₁

/-- Full rank lifts *simultaneously*. No generic-position axiom:
choose sections for the finitely many coordinate vectors, then their
matrix tends entrywise to the identity. -/
theorem eventually_top [Fintype I] {S : ℂ → Submodule ℂ (I → ℂ)}
    (h : limitRows S = ⊤) : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S t = ⊤ := by
  classical
  have hcol (j : I) : (fun i => (1 : Matrix I I ℂ) i j) ∈ limitRows S := by
    rw [h]
    exact Submodule.mem_top
  unfold limitRows at hcol
  change ∀ j : I, ∃ f : ℂ → I → ℂ, Tendsto f (𝓝[≠] 0)
    (𝓝 (fun i => (1 : Matrix I I ℂ) i j)) ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t ∈ S t at hcol
  choose f hf hmem using hcol
  let M : ℂ → Matrix I I ℂ := fun t i j => f j t i
  have hdet : Tendsto (fun t => (M t).det) (𝓝[≠] (0 : ℂ))
      (𝓝 (1 : Matrix I I ℂ).det) := by
    simp_rw [Matrix.det_apply']
    refine tendsto_finsetSum _ fun σ _ => tendsto_const_nhds.mul ?_
    exact tendsto_finsetProd _ fun j _ => (tendsto_pi_nhds.mp (hf j)) (σ j)
  have hd := hdet.eventually_ne (by rw [Matrix.det_one]; exact one_ne_zero :
    (1 : Matrix I I ℂ).det ≠ 0)
  have hm : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ j : I, f j t ∈ S t := eventually_all.mpr hmem
  refine (hd.and hm).mono fun t ht => ?_
  have hsur : Function.Surjective (M t).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht.1))
  apply top_unique
  intro v _
  obtain ⟨u,rfl⟩ := hsur v
  have ee : (M t).mulVec u = ∑ j, u j • f j t := by
    funext i
    simp only [Matrix.mulVec_apply_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  rw [ee]
  exact (S t).sum_mem fun j _ => (S t).smul_mem _ (ht.2 j)

theorem exists_top [Fintype I] {S : ℂ → Submodule ℂ (I → ℂ)}
    (h : limitRows S = ⊤) : ∃ t : ℂ, t ≠ 0 ∧ S t = ⊤ :=
  (punctured_ne_zero.and (eventually_top h)).exists

end

#print axioms eventually_top
#print axioms cancellation_mem
#print axioms exists_top

end RectangularH3.Packet
