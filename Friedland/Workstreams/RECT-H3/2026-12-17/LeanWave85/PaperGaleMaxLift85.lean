import PaperRankJet85
import PaperGaleCoordinateRank84
import PaperGaleAmbient84

/-! Realize all supported right hand sides at the actual fixed-mark Gale
operator when its coefficient array has maximal rank. -/
namespace RectangularH3.Paper
open Matrix Module
open scoped Matrix
variable {K I E H : Type} [Field K] [Infinite K]
  [Fintype I] [Fintype E] [Fintype H]
variable {J : I → Type} [∀ i, Fintype (J i)]

omit [Infinite K] [Fintype I] [Fintype E] [Fintype H] [∀ i, Fintype (J i)] in
theorem galeCoord_affine85 (b : ∀ i, J i → E → K) (G D : Matrix H I K) (t : K) :
    galeCoord84 b (G+t•D)=galeCoord84 b G+t•galeCoord84 b D := by
  apply Matrix.ext
  intro a j
  change (G a.1 j.1 + t * D a.1 j.1) * b j.1 j.2 a.2 =
      G a.1 j.1 * b j.1 j.2 a.2 + t * (D a.1 j.1 * b j.1 j.2 a.2)
  rw [add_mul,mul_assoc]

theorem actual_gale_jet85 (L : I → Submodule K (E → K))
    (b : ∀ i, Basis (J i) K (L i)) (G : Matrix H I K)
    (hmax : ∀ D : Matrix H I K, finrank K (LinearMap.range (galeLabels83 D L)) ≤
      finrank K (LinearMap.range (galeLabels83 G L)))
    (f : ∀ i, L i) (hf : galeLabels83 G L f=0) (D : Matrix H I K) :
    ∃ δ : ∀ i, L i, galeLabels83 G L δ + galeLabels83 D L f=0 := by
  let B := flattenBasis84 L b
  let R := flattenRows84 (K:=K) (H:=H) (E:=E)
  let g := fun i j => (b i j : E → K)
  let M := galeCoord84 g G
  let N := galeCoord84 g D
  have hk : M *ᵥ B f=0 := by
    have h := galeCoord_apply84 L b G f
    change M *ᵥ B f = R (galeLabels83 G L f) at h
    rwa [hf,map_zero] at h
  have hRank (t : K) : (M+t•N).rank ≤ M.rank := by
    have h : M+t•N=galeCoord84 g (G+t•D) := (galeCoord_affine85 g G D t).symm
    rw [h,galeCoord_rank84 L b (G+t•D)]
    exact (galeCoord_rank84 L b G).symm ▸ hmax (G+t•D)
  obtain ⟨y,hy⟩ := maximum_rank_jet85 M N hRank (B f) hk
  refine ⟨B.symm y,?_⟩
  have h1 := galeCoord_apply84 L b G (B.symm y)
  have h2 := galeCoord_apply84 L b D f
  change M *ᵥ B (B.symm y) = R (galeLabels83 G L (B.symm y)) at h1
  change N *ᵥ B f = R (galeLabels83 D L f) at h2
  rw [B.apply_symm_apply] at h1
  apply R.injective
  rw [map_add,←h1,←h2,map_zero]
  exact hy

theorem maximal_gale_supported_range85 (L : I → Submodule K (E → K))
    (b : ∀ i, Basis (J i) K (L i)) (G : Matrix H I K)
    (hmax : ∀ D : Matrix H I K, finrank K (LinearMap.range (galeLabels83 D L)) ≤
      finrank K (LinearMap.range (galeLabels83 G L)))
    (f : ∀ i, L i) (hf : galeLabels83 G L f=0) (P : Submodule K (E → K))
    (hF : ∀ i, (f i : E → K) ∈ P)
    (hspan : Submodule.span K (Set.range (fun i => (⟨f i,hF i⟩ : P))) = ⊤) :
    Submodule.pi Set.univ (fun _ : H => P) ≤ LinearMap.range (galeLabels83 G L) :=
  gale_supported_range84 G P L f hF hspan (actual_gale_jet85 L b G hmax f hf)

#print axioms maximal_gale_supported_range85
end RectangularH3.Paper
