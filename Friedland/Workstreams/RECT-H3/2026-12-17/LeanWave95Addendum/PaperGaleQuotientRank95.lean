import PaperGaleGraphKernel95

/-! Labelwise graph residuals and the original quotient motion have
exactly the same invisible velocity space. -/
namespace RectangularH3.Paper
open Matrix Module
open scoped Matrix
variable {K E I H P R F : Type} [Field K]
    [Fintype E] [Fintype I] [Fintype P] [DecidableEq P] [Fintype R] [Fintype F]

def galeGraphLabelMotion95 (L : I → Submodule K (E → K))
    (S : Submodule K (E → K)) (G : Matrix H I K)
    (e : P ⊕ R ≃ E) (q : P ⊕ F ≃ I) (C : Matrix R P K) :
    galeSupported83 G S L →ₗ[K] Matrix R (P ⊕ F) K where
  toFun w := fun r j => physicalGraphResidual95 e C (w.val (q j) : E → K) r
  map_add' w v := by
    ext i j
    exact congrFun ((physicalGraphResidual95 e C).map_add (w.val (q j)) (v.val (q j))) i
  map_smul' k w := by
    ext i j
    exact congrFun ((physicalGraphResidual95 e C).map_smul k (w.val (q j):E→K)) i

theorem gale_quotient_graph_rank95 (L : I → Submodule K (E → K))
    (S : Submodule K (E → K)) (G : Matrix H I K)
    (f : ∀ i,L i) (hm : ∀ i, (f i : E → K) ∈ S)
    (hspan : Submodule.span K (Set.range (fun i => (⟨f i,hm i⟩ : S))) = ⊤)
    (e : P ⊕ R ≃ E) (q : P ⊕ F ≃ I)
    (hsize : (galeSupport92 f).rank ≤ Fintype.card P)
    (hp : ((galeSupport92 f).submatrix e q).toBlocks₁₁.det ≠ 0) :
    let B := (galeSupport92 f).submatrix e q
    finrank K (LinearMap.range
      (galeGraphLabelMotion95 L S G e q (B.toBlocks₂₁*B.toBlocks₁₁⁻¹))) =
    finrank K (LinearMap.range ((quotientLabels83 S L).domRestrict
      (galeSupported83 G S L))) := by
  let B := (galeSupport92 f).submatrix e q
  let C := B.toBlocks₂₁*B.toBlocks₁₁⁻¹
  let V := physicalGraphResidual95 e C
  let T := galeGraphLabelMotion95 L S G e q C
  let D := (quotientLabels83 S L).domRestrict (galeSupported83 G S L)
  have hV : LinearMap.ker V = S := physical_graph_kernel95 f S hm hspan e q hsize hp
  have hker : LinearMap.ker T = LinearMap.ker D := by
    ext w
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro ht
      funext i
      obtain ⟨j,rfl⟩ := q.surjective i
      change S.mkQ (w.val (q j) : E → K) = 0
      apply (Submodule.Quotient.mk_eq_zero S).mpr
      have he := congrArg (fun M : Submodule K (E → K) => (w.val (q j) : E → K) ∈ M) hV
      apply he.mp
      apply LinearMap.mem_ker.mpr
      funext r
      exact congrFun (congrFun ht r) j
    · intro ht
      ext r j
      have hj : S.mkQ (w.val (q j) : E → K) = 0 := congrFun ht (q j)
      have hs : (w.val (q j) : E → K) ∈ S := (Submodule.Quotient.mk_eq_zero S).mp hj
      have he := congrArg (fun M : Submodule K (E → K) => (w.val (q j) : E → K) ∈ M) hV
      exact congrFun (LinearMap.mem_ker.mp (he.mpr hs)) r
  have hT := LinearMap.finrank_range_add_finrank_ker (K:=K)
    (V:=galeSupported83 G S L) (V₂:=Matrix R (P ⊕ F) K) T
  have hD := LinearMap.finrank_range_add_finrank_ker (K:=K)
    (V:=galeSupported83 G S L) (V₂:=(I → (E → K) ⧸ S)) D
  rw [hker] at hT
  change finrank K (LinearMap.range T) = finrank K (LinearMap.range D)
  omega

#print axioms gale_quotient_graph_rank95
end RectangularH3.Paper
