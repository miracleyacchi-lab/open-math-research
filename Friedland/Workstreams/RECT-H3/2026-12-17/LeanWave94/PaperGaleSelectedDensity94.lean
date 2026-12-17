import PaperGalePhysicalPivot93
import PaperSupportPivotDominance93

/-! Density of selected genuine support coordinates, under the stated
surjectivity of their physical first velocities. -/
namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Matrix Polynomial
variable {K E I H P R F T : Type} [Field K] [Infinite K]
    [Fintype E] [Fintype I] [Fintype H] [Fintype P] [DecidableEq P] [Fintype R] [Fintype F]
    {J : I → Type} [∀ i,Fintype (J i)]

theorem actual_gale_selected_density94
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
    (r : T → R) (p : T → P)
    (hvel : ∀ v : T → K, ∃ w : galeSupported83 G S L,
      let M := (galeSupport92 f).submatrix e q
      let N := (galeSupport92 w.val).submatrix e q
      let C := M.toBlocks₂₁ * M.toBlocks₁₁⁻¹
      ∀ l, ((N.toBlocks₂₁-C*N.toBlocks₁₁)*M.toBlocks₁₁⁻¹) (r l) (p l) = v l) :
    PolynomialDense88 {v : T → K | ∃ (Q : Matrix H I K) (u : ∀ i,L i),
      operatorMax92 L Q ∧ Q.rank = Fintype.card H ∧ galeLabels83 Q L u=0 ∧
      (galeSupport92 u).rank = (galeSupport92 f).rank ∧
      let M := (galeSupport92 u).submatrix e q
      M.toBlocks₁₁.det ≠ 0 ∧ ∀ l, (M.toBlocks₂₁*M.toBlocks₁₁⁻¹) (r l) (p l) = v l} := by
  let base := (galeSupport92 f).submatrix e q
  let C := base.toBlocks₂₁ * base.toBlocks₁₁⁻¹
  apply actual_pivot_dominance93 _ r p C
  intro v
  obtain ⟨w,hw⟩ := hvel v
  obtain ⟨D,a,g,hg,hd,hK,hR,h0,h1,hJA,_⟩ :=
    actual_gale_physical_pivot93 L b G hmax hfull f hf S hm hspan hsupport e q hsize hp w
  let M := (physicalWords91 L b a).submatrix e q
  let A := M.toBlocks₁₁
  let B := M.toBlocks₂₁
  let d := A.det
  let C₀ := (d.eval 0)⁻¹ • jet0Mat83 (B*A.adjugate)
  let V := (d.eval 0)⁻¹ • (jet1Mat83 (B*A.adjugate)-d.derivative.eval 0 • C₀)
  have hA0 : jet0Mat83 A = base.toBlocks₁₁ := by
    ext i j
    exact congrFun (congrFun h0 (.inl i)) (.inl j)
  have hB0 : jet0Mat83 B = base.toBlocks₂₁ := by
    ext i j
    exact congrFun (congrFun h0 (.inr i)) (.inl j)
  have hC : C₀ = C := by
    ext i j
    have hh := pivot_rational_trajectory93 A B C₀ 0 hd i j
    rw [(pivot_numerator_at_zero93 A B hd i j).1,zero_div,zero_add] at hh
    change C₀ i j = C i j
    change C₀ i j = (jet0Mat83 B * (jet0Mat83 A)⁻¹) i j at hh
    rwa [hA0,hB0] at hh
  have hu := Matrix.mul_nonsing_inv base.toBlocks₁₁ (Ne.isUnit hp)
  have hJA' : jet1Mat83 B-C₀*jet1Mat83 A = V * jet0Mat83 A := hJA
  have hV := congrArg (fun X : Matrix R P K => X * base.toBlocks₁₁⁻¹) hJA'
  rw [hA0, Matrix.mul_assoc, hu, Matrix.mul_one, hC] at hV
  have hA1 : jet1Mat83 A = ((galeSupport92 w.val).submatrix e q).toBlocks₁₁ := by
    ext i j
    exact congrFun (congrFun h1 (.inl i)) (.inl j)
  have hB1 : jet1Mat83 B = ((galeSupport92 w.val).submatrix e q).toBlocks₂₁ := by
    ext i j
    exact congrFun (congrFun h1 (.inr i)) (.inl j)
  rw [hA1,hB1] at hV
  refine ⟨A,B,g,hd,hg,hC,?_,?_⟩
  · intro l
    change ((d.eval 0)⁻¹ • (jet1Mat83 (B*A.adjugate)-d.derivative.eval 0 • C)) (r l) (p l) = _
    rw [← hC]
    exact (congrArg (fun X : Matrix R P K => X (r l) (p l)) hV).symm.trans (hw l)
  · intro t ht hgt
    let u := (flattenBasis84 L b).symm (fun j => (a j).eval t)
    have he : (physicalWords91 L b a).map (evalRingHom t) = galeSupport92 u :=
      physicalWords_mat_eval92 L b a t
    obtain ⟨hmax',hfull',hr⟩ := hR t hgt
    rw [he] at hr
    refine ⟨G+t•D,u,hmax',hfull',hK t,hr,?_,?_⟩
    · rw [show ((galeSupport92 u).submatrix e q).toBlocks₁₁ = A.map (evalRingHom t) from by rw [←he]; rfl]
      have hdet : A.det.eval t = (A.map (evalRingHom t)).det := (evalRingHom t).map_det A
      exact hdet ▸ ht
    · intro l
      rw [←he]; rfl

#print axioms actual_gale_selected_density94
end RectangularH3.Paper
