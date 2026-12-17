import PaperSupportPhysicalBlocks93
import PaperSupportedRegularArc93

/-! A single prescribed supported physical velocity is realized in the
actual Gale family, in the original chosen physical pivot chart. -/
namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Matrix Polynomial
variable {K E I H P R F : Type} [Field K] [Infinite K]
    [Fintype E] [Fintype I] [Fintype H] [Fintype P] [DecidableEq P] [Fintype R] [Fintype F]
    {J : I → Type} [∀ i,Fintype (J i)]

theorem actual_gale_physical_pivot93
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
    (w : galeSupported83 G S L) :
    ∃ (D : Matrix H I K) (a : (Σ i,J i) → K[X]) (g : K[X]),
      let M := (physicalWords91 L b a).submatrix e q
      let A := M.toBlocks₁₁
      let B := M.toBlocks₁₂
      let C₁ := M.toBlocks₂₁
      let N := C₁*A.adjugate
      let d := A.det
      let G₀ := (d.eval 0)⁻¹ • jet0Mat83 N
      let V := (d.eval 0)⁻¹ • (jet1Mat83 N-d.derivative.eval 0 • G₀)
      g.eval 0 ≠ 0 ∧ d.eval 0 ≠ 0 ∧
      (∀ t : K, galeLabels83 (G+t•D) L ((flattenBasis84 L b).symm (fun j => (a j).eval t)) = 0) ∧
      (∀ t : K, g.eval t ≠ 0 → operatorMax92 L (G+t•D) ∧
        (G+t•D).rank = Fintype.card H ∧
        ((physicalWords91 L b a).map (evalRingHom t)).rank = (galeSupport92 f).rank) ∧
      jet0Mat83 M = (galeSupport92 f).submatrix e q ∧
      jet1Mat83 M = (galeSupport92 w.val).submatrix e q ∧
      jet1Mat83 C₁-G₀*jet1Mat83 A = V * jet0Mat83 A ∧
      jet1Mat83 M.toBlocks₂₂-G₀*jet1Mat83 B = V * jet0Mat83 B := by
  obtain ⟨D,a,g,hg,hK,hR,h0,h1⟩ :=
    supported_regular_arc93 L b G hmax hfull f hf S hm hspan hsupport w
  let M := (physicalWords91 L b a).submatrix e q
  have hM0 : jet0Mat83 M = (galeSupport92 f).submatrix e q := by
    ext i j
    exact h0 (q j) (e i)
  have hM1 : jet1Mat83 M = (galeSupport92 w.val).submatrix e q := by
    ext i j
    exact h1 (q j) (e i)
  have he : M.toBlocks₁₁.map (evalRingHom 0) = ((galeSupport92 f).submatrix e q).toBlocks₁₁ := by
    ext i j
    exact congrFun (congrFun hM0 (.inl i)) (.inl j)
  have hd : M.toBlocks₁₁.det.eval 0 ≠ 0 := by
    rw [show M.toBlocks₁₁.det.eval 0 = (M.toBlocks₁₁.map (evalRingHom 0)).det from
      (evalRingHom (0 : K)).map_det M.toBlocks₁₁, he]
    exact hp
  have hr := physical_support_blocks93 (physicalWords91 L b a) e q g hg
    (fun t ht => le_of_eq ((hR t ht).2.2.trans hsize))
  have hJ := physical_support_pivot_jet93 M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁
    M.toBlocks₂₂ hd (fun t _ => hr t)
  exact ⟨D,a,g,hg,hd,hK,hR,hM0,hM1,hJ.2.2.1,hJ.2.2.2⟩

#print axioms actual_gale_physical_pivot93
end RectangularH3.Paper
