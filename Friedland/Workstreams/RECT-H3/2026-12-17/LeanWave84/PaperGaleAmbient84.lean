import PaperExactGaleRank83
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The coefficient variation acts on the original fixed spaces K_i.
Exact differentiation of a section lifts all right-hand sides in P. -/
namespace RectangularH3.Paper
open Matrix Module
open scoped BigOperators
variable {K V I H : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype I]

theorem actual_coefficient_onto84 (P : Submodule K V) (L : I → Submodule K V)
    (f : ∀ i, L i) (hf : ∀ i, (f i : V) ∈ P)
    (hspan : Submodule.span K (Set.range (fun i => (⟨f i,hf i⟩ : P))) = ⊤)
    (y : H → V) (hy : ∀ h, y h ∈ P) :
    ∃ D : Matrix H I K, galeLabels83 D L f=y := by
  classical
  have he (h : H) : (⟨y h,hy h⟩ : P) ∈
      Submodule.span K (Set.range (fun i => (⟨f i,hf i⟩ : P))) := by
    rw [hspan]; exact Submodule.mem_top
  choose D hD using fun h => (Submodule.mem_span_range_iff_exists_fun K).mp (he h)
  refine ⟨Matrix.of D,?_⟩
  funext h
  have hh := congrArg P.subtype (hD h)
  rw [map_sum] at hh
  simp only [map_smul] at hh
  exact hh

theorem gale_supported_range84 (G : Matrix H I K) (P : Submodule K V)
    (L : I → Submodule K V)
    (f : ∀ i, L i) (hf : ∀ i, (f i : V) ∈ P)
    (hspan : Submodule.span K (Set.range (fun i => (⟨f i,hf i⟩ : P))) = ⊤)
    (hjet : ∀ D : Matrix H I K,
      ∃ δ : ∀ i, L i, galeLabels83 G L δ + galeLabels83 D L f = 0) :
    Submodule.pi Set.univ (fun _ : H => P) ≤ LinearMap.range (galeLabels83 G L) := by
  intro y hy
  have him (h : H) : -y h ∈ P := P.neg_mem ((Submodule.mem_pi.mp hy) h (Set.mem_univ h))
  obtain ⟨D,hD⟩ := actual_coefficient_onto84 P L f hf hspan (-y) him
  obtain ⟨δ,hδ⟩ := hjet D
  refine ⟨δ,?_⟩
  rw [hD] at hδ
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hδ)

#print axioms gale_supported_range84
end RectangularH3.Paper
