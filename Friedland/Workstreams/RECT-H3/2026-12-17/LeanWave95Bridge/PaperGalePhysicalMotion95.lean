import PaperGaleQuotientRank95

/-! A regular actual Gale arc identifies all original label residuals
with the same physical chart velocity right-multiplied by the top word
matrix. Hence the original quotient dimension counts the selected
physical chart, not a larger collection of unrelated entries. -/
namespace RectangularH3.Paper
open Matrix Polynomial Module
open scoped Polynomial Matrix
variable {K E I H P R F : Type} [Field K] [Infinite K]
    [Fintype E] [Fintype I] [Fintype H] [Fintype P] [DecidableEq P] [Fintype R] [Fintype F]
    {J : I → Type} [∀ i,Fintype (J i)]

theorem actual_gale_chart_quotient_rank95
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
    (hp : ((galeSupport92 f).submatrix e q).toBlocks₁₁.det ≠ 0) :
    let B := (galeSupport92 f).submatrix e q
    let A := B.toBlocks₁₁
    let C := B.toBlocks₂₁*A⁻¹
    finrank K (LinearMap.range (actualGaleChartVelocity94 L S G e q A C)) =
      finrank K (LinearMap.range ((quotientLabels83 S L).domRestrict
        (galeSupported83 G S L))) := by
  let B := (galeSupport92 f).submatrix e q
  let A := B.toBlocks₁₁
  let C₀ := B.toBlocks₂₁*A⁻¹
  let U := B.submatrix Sum.inl id
  let T := galeGraphLabelMotion95 L S G e q C₀
  let M := actualGaleChartVelocity94 L S G e q A C₀
  have hT : T = (support_expand93 U).comp M := by
    apply LinearMap.ext
    intro w
    obtain ⟨D,a,g,hg,hd,hK,hR,h0,h1,hJA,hJB⟩ :=
      actual_gale_physical_pivot93 L b G hmax hfull f hf S hm hspan hsupport e q hsize hp w
    let B' := (physicalWords91 L b a).submatrix e q
    let d := B'.toBlocks₁₁.det
    let N := B'.toBlocks₂₁*B'.toBlocks₁₁.adjugate
    let C' := (d.eval 0)⁻¹ • jet0Mat83 N
    let V := (d.eval 0)⁻¹ • (jet1Mat83 N - d.derivative.eval 0 • C')
    have htop : jet0Mat83 B'.toBlocks₁₁ = A := by
      ext i j
      exact congrFun (congrFun h0 (.inl i)) (.inl j)
    have hbot : jet0Mat83 B'.toBlocks₂₁ = B.toBlocks₂₁ := by
      ext i j
      exact congrFun (congrFun h0 (.inr i)) (.inl j)
    have hright : jet0Mat83 B'.toBlocks₁₂ = B.toBlocks₁₂ := by
      ext i j
      exact congrFun (congrFun h0 (.inl i)) (.inr j)
    have hC : C' = C₀ := by
      ext i j
      have hh := pivot_rational_trajectory93 B'.toBlocks₁₁ B'.toBlocks₂₁ C' 0 hd i j
      rw [(pivot_numerator_at_zero93 B'.toBlocks₁₁ B'.toBlocks₂₁ hd i j).1,
        zero_div,zero_add] at hh
      change C' i j = (jet0Mat83 B'.toBlocks₂₁ * (jet0Mat83 B'.toBlocks₁₁)⁻¹) i j at hh
      change C' i j = C₀ i j
      rwa [htop,hbot] at hh
    let W := (galeSupport92 w.val).submatrix e q
    have h1a : jet1Mat83 B'.toBlocks₁₁ = W.toBlocks₁₁ := by
      ext i j
      exact congrFun (congrFun h1 (.inl i)) (.inl j)
    have h1b : jet1Mat83 B'.toBlocks₁₂ = W.toBlocks₁₂ := by
      ext i j
      exact congrFun (congrFun h1 (.inl i)) (.inr j)
    have h1c : jet1Mat83 B'.toBlocks₂₁ = W.toBlocks₂₁ := by
      ext i j
      exact congrFun (congrFun h1 (.inr i)) (.inl j)
    have h1d : jet1Mat83 B'.toBlocks₂₂ = W.toBlocks₂₂ := by
      ext i j
      exact congrFun (congrFun h1 (.inr i)) (.inr j)
    have ha : W.toBlocks₂₁-C₀*W.toBlocks₁₁ = V*A := by
      change jet1Mat83 B'.toBlocks₂₁-C'*jet1Mat83 B'.toBlocks₁₁ = V*jet0Mat83 B'.toBlocks₁₁ at hJA
      rwa [h1a,h1c,htop,hC] at hJA
    have hb : W.toBlocks₂₂-C₀*W.toBlocks₁₂ = V*B.toBlocks₁₂ := by
      change jet1Mat83 B'.toBlocks₂₂-C'*jet1Mat83 B'.toBlocks₁₂ = V*jet0Mat83 B'.toBlocks₁₂ at hJB
      rwa [h1b,h1d,hright,hC] at hJB
    have hM : M w = V := by
      change (W.toBlocks₂₁-C₀*W.toBlocks₁₁)*A⁻¹ = V
      rw [ha,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (Ne.isUnit hp),Matrix.mul_one]
    change T w = M w*U
    rw [hM]
    ext i j
    cases j with
    | inl j => exact congrFun (congrFun ha i) j
    | inr j => exact congrFun (congrFun hb i) j
  let s : P ↪ P ⊕ F := ⟨Sum.inl,Sum.inl_injective⟩
  have hU : (U.submatrix id s).det ≠ 0 := hp
  have hr := support_velocity_rank93 (W:=galeSupported83 G S L) U s hU M
  change finrank K (LinearMap.range M) = _
  rw [← hr, ← hT]
  exact gale_quotient_graph_rank95 L S G f hm hspan e q hsize.le hp

#print axioms actual_gale_chart_quotient_rank95
end RectangularH3.Paper
