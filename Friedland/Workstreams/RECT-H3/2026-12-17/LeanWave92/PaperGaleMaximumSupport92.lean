import PaperGaleSupportGuard92

/-! Choose a maximum-rank actual Gale operator and, only within that
operator-rank stratum, choose a maximum-rank physical support word. -/
namespace RectangularH3.Paper
open Matrix Module
variable {K I E H : Type} [Field K] [Fintype I] [Fintype E] [Fintype H]

theorem exists_gale_maximum_support92 (L : I → Submodule K (E → K)) :
    ∃ (G : Matrix H I K) (f : ∀ i,L i),
      (∀ Q : Matrix H I K, finrank K (LinearMap.range (galeLabels83 Q L)) ≤
        finrank K (LinearMap.range (galeLabels83 G L))) ∧
      galeLabels83 G L f = 0 ∧
      ∀ Q : Matrix H I K,
        finrank K (LinearMap.range (galeLabels83 Q L)) = finrank K (LinearMap.range (galeLabels83 G L)) →
        ∀ u : ∀ i,L i, galeLabels83 Q L u = 0 → (galeSupport92 u).rank ≤ (galeSupport92 f).rank := by
  classical
  obtain ⟨G₀,hG₀⟩ := exists_fixed_gale_max84 L (H:=H)
  let C := fun G : Matrix H I K => finrank K (LinearMap.range (galeLabels83 G L))
  let S := fun f : ∀ i,L i => (galeSupport92 f).rank
  let feasible := fun k => ∃ (G : Matrix H I K) (f : ∀ i,L i),
      C G = C G₀ ∧ galeLabels83 G L f = 0 ∧ S f = k
  have hbound (f : ∀ i,L i) : S f ≤ Fintype.card I := Matrix.rank_le_card_width _
  have h := Nat.findGreatest_spec (P:=feasible) (hbound 0)
    (show feasible (S 0) from ⟨G₀,0,rfl,map_zero _,rfl⟩)
  obtain ⟨G,f,hG,hf,hs⟩ := h
  refine ⟨G,f,fun Q => (hG₀ Q).trans_eq hG.symm,hf,fun Q hQ u hu => ?_⟩
  change S u ≤ S f
  rw [hs]
  exact Nat.le_findGreatest (hbound u) ⟨Q,u,hQ.trans hG,hu,rfl⟩

#print axioms exists_gale_maximum_support92
end RectangularH3.Paper
