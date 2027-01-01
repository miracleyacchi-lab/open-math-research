import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# 張る空間と消滅空間の次元

`S ⊆ F^ι` に対し、内積で `S` を消すベクトル全体 `ann S` について
`dim span S + dim ann S = |ι|`（`finrank_span_add_finrank_ann`）。
第8.43節の「消滅空間の次元」から階数を読む操作と、連立系の解空間の次元を
係数行の張る空間の次元で書く操作に使う。
-/

namespace RectangularH3.DuetU2

open Module Submodule Matrix

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]

/-- `S` を内積で消すベクトルの空間。 -/
def ann (S : Set (ι → F)) : Submodule F (ι → F) where
  carrier := {x | ∀ s ∈ S, x ⬝ᵥ s = 0}
  add_mem' := by intro a b ha hb s hs; rw [add_dotProduct, ha s hs, hb s hs, add_zero]
  zero_mem' := by intro s _; rw [zero_dotProduct]
  smul_mem' := by intro c a ha s hs; rw [smul_dotProduct, ha s hs, smul_zero]

theorem mem_ann {S : Set (ι → F)} {x : ι → F} : x ∈ ann S ↔ ∀ s ∈ S, x ⬝ᵥ s = 0 := Iff.rfl

theorem finrank_span_add_finrank_ann (S : Set (ι → F)) :
    finrank F (span F S) + finrank F (ann S) = Fintype.card ι := by
  classical
  let B : (ι → F) →ₗ[F] Module.Dual F (ι → F) :=
    LinearMap.mk₂ F (fun x y => x ⬝ᵥ y) add_dotProduct smul_dotProduct dotProduct_add
      dotProduct_smul
  let φ := (span F S).subtype.dualMap ∘ₗ B
  have hker : LinearMap.ker φ = ann S := by
    ext x
    simp only [LinearMap.mem_ker, mem_ann]
    constructor
    · intro h s hs
      have := LinearMap.congr_fun h ⟨s, subset_span hs⟩
      simpa [φ, B] using this
    · intro h
      ext ⟨s, hs⟩
      simp only [φ, B, LinearMap.comp_apply, LinearMap.dualMap_apply, Submodule.subtype_apply,
        LinearMap.mk₂_apply, LinearMap.zero_apply]
      induction hs using Submodule.span_induction with
      | mem y hy => exact h y hy
      | zero => exact dotProduct_zero x
      | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
      | smul c a _ ha => rw [dotProduct_smul, ha, smul_zero]
  have hsurj : Function.Surjective φ := by
    intro f
    obtain ⟨g, hg⟩ := LinearMap.exists_extend (K := F) (p := span F S) f
    refine ⟨fun i => g (Pi.single i 1), ?_⟩
    ext ⟨s, hs⟩
    have : f ⟨s, hs⟩ = g s := by
      rw [← hg]; rfl
    rw [this]
    simp only [φ, B, LinearMap.comp_apply, LinearMap.dualMap_apply, Submodule.subtype_apply,
      LinearMap.mk₂_apply]
    conv_rhs => rw [show s = ∑ i, s i • Pi.single i (1 : F) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
    Module.finrank_fintype_fun_eq_card] at this
  exact this

theorem finrank_ann_le (S : Set (ι → F)) (r : ℕ) (h : r ≤ finrank F (span F S)) :
    finrank F (ann S) ≤ Fintype.card ι - r := by
  have := finrank_span_add_finrank_ann S; omega

theorem le_finrank_span (S : Set (ι → F)) (δ : ℕ) (h : finrank F (ann S) ≤ δ) :
    Fintype.card ι - δ ≤ finrank F (span F S) := by
  have := finrank_span_add_finrank_ann S; omega

end RectangularH3.DuetU2
