import PaperGaleVelocityLinear94
import PaperChartVelocityMatrix95

/-! Choose the actual selected support entries from the image of the
physical supported velocity map. No surjectivity on unselected entries
or global movement in all Grassmannian coordinates is assumed. -/
namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Matrix Polynomial BigOperators
variable {K E I H P R F T : Type} [Field K] [Infinite K]
  [Fintype E] [Fintype I] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype R] [Fintype F] [Fintype T] {J : I → Type} [∀ i,Fintype (J i)]

theorem gale_rank_selected_density94
    (L : I → Submodule K (E → K)) (b : ∀ i, Basis (J i) K (L i))
    (G : Matrix H I K) (hmax : operatorMax92 L G) (hfull : G.rank = Fintype.card H)
    (f : ∀ i,L i) (hf : galeLabels83 G L f=0)
    (S : Submodule K (E → K)) (hm : ∀ i, (f i : E → K) ∈ S)
    (hspan : Submodule.span K (Set.range (fun i => (⟨f i,hm i⟩ : S))) = ⊤)
    (hsupport : ∀ (Q : Matrix H I K) (u : ∀ i,L i), operatorMax92 L Q →
      Q.rank = Fintype.card H → galeLabels83 Q L u=0 →
        (galeSupport92 u).rank ≤ (galeSupport92 f).rank)
    (e : P ⊕ R ≃ E) (q : P ⊕ F ≃ I)
    (hsize : (galeSupport92 f).rank = Fintype.card P)
    (hp : ((galeSupport92 f).submatrix e q).toBlocks₁₁.det ≠ 0)
    (basis : Basis T K (galeSupported83 G S L)) :
    let B := (galeSupport92 f).submatrix e q
    let A := B.toBlocks₁₁
    let C := B.toBlocks₂₁*A⁻¹
    let motion := actualGaleChartVelocity94 L S G e q A C
    ∃ r : Fin (finrank K (LinearMap.range motion)) ↪ R×P,
      PolynomialDense88 {v | ∃ (Q : Matrix H I K) (u : ∀ i,L i),
        operatorMax92 L Q ∧ Q.rank=Fintype.card H ∧ galeLabels83 Q L u=0 ∧
        (galeSupport92 u).rank = (galeSupport92 f).rank ∧
        let M := (galeSupport92 u).submatrix e q
        M.toBlocks₁₁.det ≠ 0 ∧
        ∀ l, (M.toBlocks₂₁*M.toBlocks₁₁⁻¹) (r l).1 (r l).2 = v l} := by
  dsimp only
  let B := (galeSupport92 f).submatrix e q
  let L₀ := actualGaleChartVelocity94 L S G e q B.toBlocks₁₁
    (B.toBlocks₂₁*B.toBlocks₁₁⁻¹)
  change ∃ r : Fin (finrank K (LinearMap.range L₀)) ↪ R×P, _
  obtain ⟨r,hr⟩ := projected_derivative_surj87 (chartVelocityMatrix95 (W := galeSupported83 G S L) basis L₀)
  let a := finCongr (chart_velocity_rank95 basis L₀).symm
  let r' := a.toEmbedding.trans r
  refine ⟨r',?_⟩
  apply actual_gale_selected_density94 L b G hmax hfull f hf S hm hspan hsupport e q hsize hp
    (fun i => (r' i).1) (fun i => (r' i).2)
  intro v
  obtain ⟨u,hu⟩ := hr (fun l => v (a.symm l))
  let w := ∑ j, u j • basis j
  refine ⟨w,fun l => ?_⟩
  have he := (congrFun (chart_velocity_eval95 basis L₀ u) (r (a l))).symm.trans
    (congrFun hu (a l))
  rw [a.symm_apply_apply] at he
  exact he

#print axioms gale_rank_selected_density94
end RectangularH3.Paper
