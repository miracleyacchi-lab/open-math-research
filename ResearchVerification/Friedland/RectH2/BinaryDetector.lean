import ResearchVerification.Friedland.RectH2.DenseSupportWitness
import ResearchVerification.Friedland.RectH2.TriangularRightChart

/-! f1228468 §4 restricted to the original full-owner dimensions.
The budget forces at most one low singleton per high group. We can
therefore recover each length-two row by five consecutive moments,
without a genericity assumption on an extra quadratic. -/
namespace ResearchVerification.Friedland.RectH2.BinaryDetector
open Matrix WeightedMoments ActualPathBlocks TriangularRightChart

theorem five {N : Type} (S : Finset N) (hc : S.card ≤ 5)
    (x w : N → ℂ) (hi : Function.Injective x)
    (h : ∀ k : ℕ, k < 5 → (∑ i ∈ S, w i * x i ^ k) = 0) :
    ∀ i ∈ S, w i = 0 := by
  classical
  let e := Fintype.equivFin (↥S)
  have hz : (fun j => w (e.symm j).val) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f:=fun j => x (e.symm j).val) (hi.comp (Subtype.val_injective.comp e.symm.injective))
    intro k
    rw [← Equiv.sum_comp e (fun j => w (e.symm j).val * x (e.symm j).val ^ k.val)]
    simp only [Equiv.symm_apply_apply]
    rw [Finset.sum_coe_sort S (fun i => w i * x i ^ k.val)]
    exact h _ (lt_of_lt_of_le k.isLt (by simpa using hc))
  intro i hS
  simpa using congrFun hz (e ⟨i,hS⟩)

/-- The length-two diagonal equation gives Y₀ = −x³Y₁. The inverse
moment at row zero supplies the missing exponent two. -/
theorem local_zero {N : Type} (S : Finset N) (hc : S.card ≤ 5)
    (x : N → ℂ) (hi : Function.Injective x) (hn : ∀ n, x n ≠ 0)
    (d : ℕ) (hd : d ≤ 2) (Y : Fin d → N → ℂ)
    (he : ∀ n, (∑ j : Fin d, x n ^ (3*j.val) * Y j n) = 0)
    (h0 : ∀ j, (∑ n ∈ S, Y j n) = 0)
    (h1 : ∀ j, (∑ n ∈ S, Y j n * x n) = 0)
    (hm : ∀ j, j.val=0 → (∑ n ∈ S, Y j n * (x n)⁻¹) = 0) :
    ∀ j, ∀ n ∈ S, Y j n = 0 := by
  interval_cases d
  · intro j
    exact Fin.elim0 j
  · intro j n _
    fin_cases j
    simpa using he n
  · have hz (n : N) : Y 0 n = -(x n ^ 3 * Y 1 n) := by
      apply eq_neg_of_add_eq_zero_left
      simpa [Fin.sum_univ_two] using he n
    have h2 (n : N) : Y 1 n * x n ^ 2 = -(Y 0 n * (x n)⁻¹) := by
      rw [hz]
      field_simp [hn n]
    have h3 (n : N) : Y 1 n * x n ^ 3 = -Y 0 n := by rw [hz]; ring
    have h4 (n : N) : Y 1 n * x n ^ 4 = -(Y 0 n * x n) := by rw [hz]; ring
    have hv : ∀ n ∈ S, Y 1 n = 0 := by
      apply five S hc x _ hi
      intro k hk
      interval_cases k
      · simpa using h0 1
      · simpa using h1 1
      · simp only [h2, Finset.sum_neg_distrib, hm 0 rfl, neg_zero]
      · simp only [h3, Finset.sum_neg_distrib, h0, neg_zero]
      · simp only [h4, Finset.sum_neg_distrib, h1, neg_zero]
    intro j n hS
    fin_cases j
    · simp [hz n, hv n hS]
    · exact hv n hS

variable {B L : Type} [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]

def owner (f : L → B) (n : Nodes B L) := Sum.elim id f n.1
def fibre (f : L → B) (b : B) := Finset.univ.filter (fun n : Nodes B L => b=owner f n)
def tag : Nodes B L → Fin 4 ⊕ Unit
  | ⟨.inl _,i⟩ => .inl i
  | ⟨.inr _,_⟩ => .inr ()

omit [DecidableEq L] in
theorem small (f : L → B) (hf : Function.Injective f) (b : B) :
    (fibre f b).card ≤ 5 := by
  have hin : Set.InjOn (tag (B:=B) (L:=L)) ↑(fibre f b) := by
    intro n hn m hm h
    have ho : owner f n = owner f m :=
      (Finset.mem_filter.mp hn).2.symm.trans (Finset.mem_filter.mp hm).2
    rcases n with ⟨b₁|l₁,i⟩ <;> rcases m with ⟨b₂|l₂,j⟩
    · change b₁=b₂ at ho
      subst b₂
      have hij : i=j := Sum.inl.inj h
      subst j
      rfl
    · cases h
    · cases h
    · have hl := hf (show f l₁ = f l₂ from ho)
      subst l₂
      have hij : i=j := Subsingleton.elim (α:=Fin 1) _ _
      subst j
      rfl
  rw [← Finset.card_image_of_injOn hin]
  exact le_trans (Finset.card_le_univ _) (by simp)

def share (f : L → B) (b : B) (l : L) : ℂ := if b=f l then 1 else 0

abbrev t (B L : Type) : B ⊕ L → ℕ := lengths

omit [Fintype B] [Fintype L] in
theorem pick (f : L → B) (b : B) (x : Nodes B L → ℂ) (hn : ∀ n,x n ≠ 0)
    (n : Nodes B L) :
    columns (t B L) 0 x (weights (share f)) n ⟨.inl b,(0:Fin 1)⟩ =
    if b=owner f n then 1 else 0 := by
  change weights (share f) n (.inl b) * (x n)⁻¹ * x n ^ 1 = _
  rw [pow_one,mul_assoc,inv_mul_cancel₀ (hn n),mul_one]
  rcases n with ⟨b|l,i⟩ <;> rfl

variable {G : Type} [Fintype G] [DecidableEq G]

theorem first_zero (s : G → ℕ) (X : Matrix (Input s) (Output (t B L)) ℂ)
    (hX : paired s (t B L) X=0) (g : G) (j : Fin (s g)) (hj : j.val=0) (b : B) :
    X ⟨g,j⟩ (low (t B L) ⟨.inl b,(0:Fin 1)⟩)=0 := by
  have h := congrFun ((paired_zero_iff _ _ X).mp hX g (.inl b)) ((0:Fin 1),0)
  rw [CanonicalMatrix.action] at h
  have hg : 0 < s g := by omega
  have hje : j=⟨0,hg⟩ := Fin.ext hj
  subst j
  simpa [CanonicalMatrix.pad, hg, block, low] using h

/-- Use the actual inverse moments, including the equation on the
first entry of the paired block. All five sums use the same fibre. -/
theorem inject (s : G → ℕ) (hs : ∀ g, s g ≤ 2)
    (f : L → B) (hf : Function.Injective f)
    (x : Nodes B L → ℂ) (hn : ∀ n,x n ≠ 0) (hi : Function.Injective x)
    (V : Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV : V * evaluation (t B L) 0 x (weights (share f)) = 1)
    (X : Matrix (Input s) (Output (t B L)) ℂ) (hX : paired s (t B L) X=0)
    (hE : ∀ g n, DiagonalEvaluation.diagonalArray s (t B L) x
       (projection (t B L) 0 V) X g n = 0) : X=0 := by
  let T := t B L
  let C := columns T 0 x (weights (share f))
  let M := X * projection T 0 V
  have hz : M * C = 0 := by
    dsimp only [M, C]
    rw [Matrix.mul_assoc, moment_zero _ _ _ _ _ hV,Matrix.mul_zero]
  have h₁ : M * diagonal x * C = 0 := by
    dsimp only [M,C]
    rw [Matrix.mul_assoc X,Matrix.mul_assoc X,moment_one _ _ _ _ _ hV,Matrix.mul_zero]
  let Q : Matrix (Output T) (Input T) ℂ := fun o i => if o = low T i then 1 else 0
  have hm : M * diagonal (fun n => (x n)⁻¹) * C =
      X * Q := by
    dsimp only [M,C]
    rw [Matrix.mul_assoc X,Matrix.mul_assoc X,moment_inverse _ _ _ _ _ hV hn]
  have hM : M=0 := by
    ext ⟨g,j⟩ n
    let b := owner f n
    let i : Input T := ⟨.inl b,(0:Fin 1)⟩
    have hc (m) : C m i = if b=owner f m then 1 else 0 := pick f b x hn m
    refine local_zero (fibre f b) (small f hf b) x hi hn _ (hs g)
      (fun a => M ⟨g,a⟩) (hE g) ?_ ?_ ?_ j n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
    · intro a
      have h := congrArg (fun A : Matrix (Input s) (Input T) ℂ => A ⟨g,a⟩ i) hz
      simpa only [Matrix.mul_apply,Matrix.zero_apply,hc,mul_ite,mul_one,mul_zero,
        fibre,Finset.sum_filter] using h
    · intro a
      have h := congrArg (fun A : Matrix (Input s) (Input T) ℂ => A ⟨g,a⟩ i) h₁
      simp only [Matrix.mul_apply (N:=C),Matrix.mul_diagonal] at h
      simpa only [Matrix.zero_apply,hc,mul_ite,
        mul_one,mul_zero,fibre,Finset.sum_filter] using h
    · intro a ha
      have h := congrArg (fun A : Matrix (Input s) (Input T) ℂ => A ⟨g,a⟩ i) hm
      have he : X ⟨g,a⟩ (low T i) = 0 := first_zero s X hX g a ha b
      simp only [Matrix.mul_apply (N:=C), Matrix.mul_diagonal, Matrix.mul_apply (M:=X) (N:=Q)] at h
      simpa [Q,hc,mul_ite,fibre,Finset.sum_filter,he] using h
  let R := (evaluation T 0 x (weights (share f))).submatrix id (rowIndex T 0)
  have hp : projection T 0 V * R = 1 := by
    ext o p
    change (V * evaluation T 0 x (weights (share f))) (rowIndex T 0 o) (rowIndex T 0 p) = _
    rw [hV]
    simp only [Matrix.one_apply,(row_injective T 0).eq_iff]
  calc
    X = M * R := by dsimp only [M]; rw [Matrix.mul_assoc,hp,Matrix.mul_one]
    _ = 0 := by rw [hM,Matrix.zero_mul]

open ActualSupportRank PolynomialRightChart RegularRightChart ActualGenericCompletion MvPolynomial

theorem regular (s : G → ℕ) (hs : ∀ g, s g ≤ 2)
    (f : L → B) (hf : Function.Injective f) :
    ∃ p : Param (t B L) → ℂ, eval p (regularPoly (t B L))≠0 ∧
      ∀ A : Residual s (t B L), (∀ n,canonicalColumns s (t B L) p n A=0) → A=0 := by
  let T := t B L
  obtain ⟨x,hn,hcube,_⟩ := LagrangeRightChart.exists_global_nodes T
  have hi : Function.Injective x := fun _ _ h => hcube (congrArg (· ^ 3) h)
  let y := fun b i => x (highNode b i)
  let z := fun l => x (lowNode l)
  have hy (b : B) : Function.Injective (y b) := by
    intro i j h
    have h' := hi h
    exact Fin.ext (congrArg (fun n : Nodes B L => n.2.val) h')
  have he : nodes y z=x := by
    funext n
    rcases n with ⟨b|l,i⟩
    · rfl
    · have hh : i=0 := Subsingleton.elim (α:=Fin 1) _ _
      subst i
      rfl
  obtain ⟨V,hV⟩ := exists_inverse y z (share f) hy (fun _ _ => hn _) (fun _ => hn _)
  unfold chart at hV
  rw [he] at hV
  let p : Param T → ℂ := Sum.elim x (fun q => weights (share f) q.1 q.2)
  have hv : V * evaluation T 0 (node T p) (weight T p)=1 := hV
  have hp : eval p (regularPoly T)≠0 := (regular_iff T p).mpr
    ⟨hn,hi,Matrix.det_ne_zero_of_left_inverse hv⟩
  have hI : V=canonicalInverse T p := canonical_unique T p hp V hv
  refine ⟨p,hp,?_⟩
  intro A hA
  apply Subtype.ext
  apply inject s hs f hf x hn hi V hV A.val A.property
  intro g n
  rw [hI]
  exact congrFun (hA n) g

#print axioms regular
end ResearchVerification.Friedland.RectH2.BinaryDetector

/-! Transfer the regular detector through the existing common-minimum,
joint-chart, residual-elimination and finite-deformation steps.
The path cap in the old wrappers was used only to produce this detector. -/
namespace ResearchVerification.Friedland.RectH2.ActualGenericCompletion
open ActualSupportRank RegularRightChart PolynomialRightChart MvPolynomial

def HasDetector {G H : Type} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (s : G → ℕ) (t : H → ℕ) : Prop :=
  ∃ p : Param t → ℂ, eval p (regularPoly t)≠0 ∧
    ∀ A : Residual s t, (∀ n,canonicalColumns s t p n A=0) → A=0

end ResearchVerification.Friedland.RectH2.ActualGenericCompletion

namespace ResearchVerification.Friedland.RectH2.ActualGenericCompletion

open Matrix Module WeightedMoments PolynomialRightChart
  ActualSupportRank RegularRightChart MvPolynomial

section Actual
variable {G H : Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H]

theorem minimum_injective_of_detector (s : G → ℕ) (t : H → ℕ)
    (hchart : ActualGenericCompletion.HasDetector s t)
    (p : Param t → ℂ)
    (hmin : ∀ q : Param t → ℂ, eval q (regularPoly t)≠0 →
      ∀ S : Finset (Nodes t),
        finrank ℂ (SupportDimension.supported (canonicalColumns s t p) S) ≤
        finrank ℂ (SupportDimension.supported (canonicalColumns s t q) S)) :
    ∀ A : Residual s t, (∀ n,canonicalColumns s t p n A=0) → A=0 := by
  obtain ⟨q,hq,hdet⟩ := hchart
  have H := hmin q hq ∅
  rw [SupportDimension.supported_empty _ hdet,finrank_bot] at H
  have he : SupportDimension.supported (canonicalColumns s t p) ∅=⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero H)
  intro A hA
  have hmem : A ∈ SupportDimension.supported (canonicalColumns s t p) ∅ :=
    fun n _ => hA n
  rw [he] at hmem
  simpa only [Submodule.mem_bot] using hmem

theorem exists_actual_scalar_tests_of_detector (s : G → ℕ) (t : H → ℕ)
    (hchart : ActualGenericCompletion.HasDetector s t)
    (hdim : finrank ℂ (Residual s t)≤Fintype.card (Nodes t)) :
    ∃ p : Param t → ℂ, eval p (regularPoly t)≠0 ∧
      ∃ ell : Nodes t → Module.Dual ℂ (G → ℂ),
        ∀ A : Residual s t, (∀ n,ell n (canonicalColumns s t p n A)=0) → A=0 := by
  classical
  obtain ⟨p,hp,hmin⟩ := exists_common_minimum s t
  let f (k : ℕ) : ℕ :=
    if h : ∃ S : Finset (Nodes t), S.card=k then
      finrank ℂ (SupportDimension.supported (canonicalColumns s t p) (Classical.choose h))
    else 0
  have hsym (S : Finset (Nodes t)) :
      finrank ℂ (SupportDimension.supported (canonicalColumns s t p) S)=f S.card := by
    have he : ∃ T : Finset (Nodes t), T.card=S.card := ⟨S,rfl⟩
    dsimp only [f]
    rw [dif_pos he]
    exact minimum_symmetry s t p hp hmin S (Classical.choose he)
      (Classical.choose_spec he).symm
  exact ⟨p,hp,DiagonalCompletion.symmetric_diagonal_completion
    (canonicalColumns s t p) f (minimum_injective_of_detector s t hchart p hmin) hdim hsym⟩

end Actual

end ResearchVerification.Friedland.RectH2.ActualGenericCompletion

namespace ResearchVerification.Friedland.RectH2.JointEvaluationChart

open Matrix Module WeightedMoments PolynomialRightChart
  ActualSupportRank RegularRightChart ActualGenericCompletion
  SharedWeightOpen LeftRankOpen MvPolynomial
open scoped BigOperators

section Chart
variable {G H J : Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H]

theorem exists_joint_chart_of_detector [Fintype J] (s : G → ℕ) (t : H → ℕ)
    (e : Nodes t ⊕ J ≃ Index s 1)
    (hchart : ActualGenericCompletion.HasDetector s t)
    (hdim : finrank ℂ (Residual s t)≤Fintype.card (Nodes t)) :
    ∃ p : Param t → ℂ, eval p (regularPoly t)≠0 ∧
      ∃ z : Nodes t ⊕ J → ℂ, Function.Injective z ∧
        (∀ i,z i≠0) ∧ (∀ i,z (.inl i)=node t p i) ∧
      ∃ a : Alpha (Nodes t) J G → ℂ,
      ∃ V : Matrix (Index s 1) (Index s 1) ℂ,
        V*evaluation s 1 (z ∘ e.symm) (leftAlpha s e a)=1 ∧
        (LeftStackedRank.leftStack s (z ∘ e.symm) V).rank =
          2*Fintype.card (Output s) ∧
        LinearMap.ker (LeftStackedRank.leftStack s (z ∘ e.symm) V).mulVecLin =
          LinearMap.range (columns s 1 (z ∘ e.symm) (leftAlpha s e a)).mulVecLin ∧
        LinearMap.ker (RightStackedRank.rightStack t (node t p) (weight t p)).mulVecLin =
          LinearMap.range (projection t 0 (canonicalInverse t p)).transpose.mulVecLin ∧
        (∀ X : Residual s t,
          (∀ i : Nodes t, (columns s 1 z (fun n g => a (n,g)) * X.val *
            projection t 0 (canonicalInverse t p)) (.inl i) i=0) → X=0) := by
  classical
  obtain ⟨p,hp,ell,hell⟩ := exists_actual_scalar_tests_of_detector s t hchart hdim
  obtain ⟨hn,hi,_⟩ := (regular_iff t p).mp hp
  obtain ⟨z,hzi,hzn,hze⟩ := extend_nodes (J:=J) (node t p) hi hn
  obtain ⟨Q,hQ,hleft⟩ := exists_left_rank_open s e z hzi hzn
  obtain ⟨a,ha,hsep⟩ := exists_weights_with_open (residualBasis s t)
    (canonicalColumns s t p) ell hell Q hQ
  obtain ⟨V,hV,hr⟩ := hleft a ha
  refine ⟨p,hp,z,hzi,hzn,hze,a,V,hV,hr,?_,?_,?_⟩
  · exact exact_generic_left_kernel s (z ∘ e.symm) (leftAlpha s e a) V hV hr
  · exact RightStackedRank.exact_right_kernel t (node t p) (weight t p)
      (canonicalInverse t p) (Equiv.refl (Nodes t)) (canonical_left_inverse t p hp)
  · intro X hX
    apply hsep X
    intro i
    rw [← shared_diagonal s t p z hze hn a X i]
    exact hX i

end Chart

end ResearchVerification.Friedland.RectH2.JointEvaluationChart

namespace ResearchVerification.Friedland.RectH2.ResidualFactorization

open Matrix Module WeightedMoments

section Actual
variable {G H N O : Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H] [Fintype N] [DecidableEq N]
  [Fintype O] [DecidableEq O]

theorem exists_residual_elimination_chart_of_detector {J : Type} [Fintype J]
    (s : G → ℕ) (t : H → ℕ)
    (e : PolynomialRightChart.Nodes t ⊕ J ≃ Index s 1)
    (hchart : ActualGenericCompletion.HasDetector s t)
    (hdim : finrank ℂ (ActualSupportRank.Residual s t)≤
      Fintype.card (PolynomialRightChart.Nodes t)) :
    ∃ p : PolynomialRightChart.Param t → ℂ,
      MvPolynomial.eval p (RegularRightChart.regularPoly t)≠0 ∧
      ∃ z : PolynomialRightChart.Nodes t ⊕ J → ℂ, Function.Injective z ∧
        (∀ i,z i≠0) ∧ (∀ i,z (.inl i)=PolynomialRightChart.node t p i) ∧
      ∃ a : SharedWeightOpen.Alpha (PolynomialRightChart.Nodes t) J G → ℂ,
      ∃ V : Matrix (Index s 1) (Index s 1) ℂ,
        V*evaluation s 1 (z ∘ e.symm) (LeftRankOpen.leftAlpha s e a)=1 ∧
        (LeftStackedRank.leftStack s (z ∘ e.symm) V).rank =
          2*Fintype.card (Output s) ∧
        ∀ M : Matrix (Index s 1) (PolynomialRightChart.Nodes t) ℂ,
          LeftStackedRank.leftStack s (z ∘ e.symm) V*M=0 →
          RightStackedRank.rightStack t (PolynomialRightChart.node t p)
            (PolynomialRightChart.weight t p)*M.transpose=0 →
          projection s 1 V*
            LaurentProjection.laurentWeight (z ∘ e.symm)
              (PolynomialRightChart.node t p) M*
            columns t 0 (PolynomialRightChart.node t p)
              (PolynomialRightChart.weight t p)=0 →
          (∀ j : PolynomialRightChart.Nodes t,M (e (.inl j)) j=0) →
          M=0 := by
  classical
  obtain ⟨p,hp,z,hzi,hzn,hze,a,V,hV,hr,hL,hR,hsep⟩ :=
    JointEvaluationChart.exists_joint_chart_of_detector s t e hchart hdim
  have hW := RegularRightChart.canonical_left_inverse t p hp
  have hn := ((RegularRightChart.regular_iff t p).mp hp).1
  refine ⟨p,hp,z,hzi,hzn,hze,a,V,hV,hr,?_⟩
  intro M hPM hQM hproj hdiag
  apply residual_zero_of_projection_and_diagonal s t (z ∘ e.symm)
    (PolynomialRightChart.node t p) (LeftRankOpen.leftAlpha s e a)
    (PolynomialRightChart.weight t p) V (RegularRightChart.canonicalInverse t p)
    hV hW (fun i => hzn (e.symm i)) hn hL hR (fun j => e (.inl j))
    _ M hPM hQM hproj hdiag
  intro X hX
  apply hsep X
  intro j
  rw [← diagonal_reindex s t e z a (RegularRightChart.canonicalInverse t p) X.val j]
  exact hX j

end Actual

end ResearchVerification.Friedland.RectH2.ResidualFactorization

namespace ResearchVerification.Friedland.RectH2.LocalPathWitness

open Matrix Module WeightedMoments PartialTangent ChartFactorBases
  ConormalElimination ConormalFiniteLift
open scoped BigOperators

section Chart
variable {G H J : Type} [Fintype G] [Fintype H] [Fintype J]
  [DecidableEq G] [DecidableEq H]

theorem spans_of_joint_path_chart_of_detector (s : G → ℕ) (t : H → ℕ)
    (e : PolynomialRightChart.Nodes t ⊕ J ≃ Index s 1)
    (own : Index s 1 → Bool)
    (hown : ∀ o : PolynomialRightChart.Nodes t,own (e (.inl o))=true)
    (hchart : ActualGenericCompletion.HasDetector s t)
    (hdim : finrank ℂ (ActualSupportRank.Residual s t)≤
      Fintype.card (PolynomialRightChart.Nodes t)) :
    Spans (I:=Fin 3) (J:=Output s ⊕ Input s) (K:=Output t ⊕ Input t) own := by
  classical
  obtain ⟨p,hp,z,hzi,hzn,hze,a,W,hW,_,hsep⟩ :=
    ResidualFactorization.exists_residual_elimination_chart_of_detector s t e hchart hdim
  let x : Index s 1 → ℂ := z ∘ e.symm
  let beta := PolynomialRightChart.weight t p
  let y := PolynomialRightChart.node t p
  let d : PolynomialRightChart.Nodes t → Index s 1 := fun o => e (.inl o)
  let P := projection s 1 W
  let Q := columns t 0 y beta
  have hx : Function.Injective x := hzi.comp e.symm.injective
  have hn : ∀ n,x n≠0 := fun n => hzn (e.symm n)
  have hxy : x ∘ d=y := by
    funext o
    simpa only [x,d,Function.comp_apply,Equiv.symm_apply_apply,y] using hze o
  obtain ⟨Y,L,hPY,hLY⟩ :=
    left_factors s x (LeftRankOpen.leftAlpha s e a) W hW
  obtain ⟨Z,R,hZQ,hZR⟩ := right_factors t y beta
    (RegularRightChart.canonicalInverse t p)
    (RegularRightChart.canonical_left_inverse t p hp)
  let zfull : Index s 1 → (Output t ⊕ Input t) → ℂ :=
    fun n k => (e.symm n).elim (fun o => Z k o) (fun _ => 0)
  have hZ : rightFactors d zfull=Z := by
    ext k o
    simp only [rightFactors,Matrix.of_apply,zfull,d,Equiv.symm_apply_apply,Sum.elim_inl]
  have hP : P*leftFactors Y=0 := hPY
  have hQ : rightFactors d zfull*Q=0 := by rw [hZ]; exact hZQ
  have hL : L*leftFactors Y=1 := hLY
  have hR : rightFactors d zfull*R=1 := by rw [hZ]; exact hZR
  have hkill : ∀ M : Matrix (Index s 1) (PolynomialRightChart.Nodes t) ℂ,
      P*M=0 → M*Q=0 → P*diagonal x*M=0 →
      M*diagonal (x ∘ d)*Q=0 →
      P*LaurentProjection.laurentWeight x (x ∘ d) M*Q=0 →
      (∀ o,M (d o) o=0) → M=0 := by
    intro M h0 h1 h2 h3 h4 h5
    rw [hxy] at h3 h4
    obtain ⟨hLeft,hRight⟩ := moment_to_stacks s t x y beta W M h0 h2 h1 h3
    exact hsep M hLeft hRight h4 h5
  obtain ⟨eps,_,hspan⟩ := exists_actual_tangent P Q own d hown x hx hn
    Y zfull hP hQ L R hL hR hkill
  exact ⟨_,Y,zfull,hspan⟩

end Chart

section Local
variable {G H : Type} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]

theorem witness_of_paths_of_detector (s : G → ℕ) (t : H → ℕ)
    (b T q p : ℕ) (hpq : p≤q)
    (hq : Fintype.card (Index s 1)=q)
    (hp : Fintype.card (Index t 0)=p)
    (hb : Fintype.card (Output s ⊕ Input s)=b)
    (hT : Fintype.card (Output t ⊕ Input t)=T)
    (hchart : ActualGenericCompletion.HasDetector s t)
    (hbudget : (∑ g : G, ∑ h : H, (s g - t h)) ≤ p) :
    Witness b T q p := by
  classical
  have hd : finrank ℂ (ActualSupportRank.Residual s t)≤
      Fintype.card (PolynomialRightChart.Nodes t) := by
    change finrank ℂ (LinearMap.ker (GroupedPathKernel.pairedLin s t))≤
      Fintype.card (Index t 0)
    rw [GroupedPathKernel.grouped_kernel_dimension,hp]
    exact hbudget
  have hc : Fintype.card (PolynomialRightChart.Nodes t ⊕ Fin (q-p)) =
      Fintype.card (Index s 1) := by
    change Fintype.card (Index t 0 ⊕ Fin (q-p))=Fintype.card (Index s 1)
    rw [Fintype.card_sum,Fintype.card_fin,hp,hq]
    omega
  let e : PolynomialRightChart.Nodes t ⊕ Fin (q-p) ≃ Index s 1 :=
    Fintype.equivOfCardEq hc
  let own : Index s 1 → Bool :=
    (leftOwner (R:=PolynomialRightChart.Nodes t) (S:=Fin (q-p))) ∘ e.symm
  have hown (o : PolynomialRightChart.Nodes t) : own (e (.inl o))=true := by
    simp [own,leftOwner]
  have hs := spans_of_joint_path_chart_of_detector s t e own hown hchart hd
  let ep : Fin p ≃ PolynomialRightChart.Nodes t :=
    Fintype.equivOfCardEq (by
      change Fintype.card (Fin p) = Fintype.card (Index t 0)
      rw [Fintype.card_fin,hp])
  let eR : Fin p ⊕ Fin (q-p) ≃ Index s 1 :=
    (ep.sumCongr (Equiv.refl (Fin (q-p)))).trans e
  have hlabels : own ∘ eR=leftOwner (R:=Fin p) (S:=Fin (q-p)) := by
    funext n
    cases n <;> simp [own,eR,leftOwner]
  have hr := reindex_labels eR own hs
  rw [hlabels] at hr
  let eJ : Fin b ≃ Output s ⊕ Input s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hb])
  let eK : Fin T ≃ Output t ⊕ Input t :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hT])
  exact reindex_axes eJ eK _ hr

end Local

end ResearchVerification.Friedland.RectH2.LocalPathWitness

namespace ResearchVerification.Friedland.RectH2.BinaryDetector

open WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness

theorem one_zero_witness (a g B D b c r : ℕ) (hf : D ≤ B)
    (hq : r=3*(2*a+g)+2*(a+g))
    (hb : b=2*(2*a+g)+(a+g))
    (hp : r=3*B+(B+D))
    (hc : c=2*B+(B+D))
    (hsl : 0 ≤ slack b c r r) : Witness b c r r := by
  let s := balanced 1 a g
  let v := balanced 0 B D
  have hq' : Fintype.card (Index s 1)=r := by
    simp only [s,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  have hp' : Fintype.card (Index v 0)=r := by
    simp only [v,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  have hb' : Fintype.card (Output s ⊕ Input s)=b := by
    rw [factor_card]
    simp only [s,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  have hc' : Fintype.card (Output v ⊕ Input v)=c := by
    rw [factor_card]
    simp only [v,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  have horder (i j) : v j ≤ s i :=
    (balanced_bounds 0 B D j).2.trans (balanced_bounds 1 a g i).1
  apply LocalPathWitness.witness_of_paths_of_detector s v b c r r le_rfl hq' hp' hb' hc'
  · exact regular s (fun i => (balanced_bounds 1 a g i).2)
      (Fin.castLE hf) (fun _ _ he => Fin.ext (congrArg (fun i : Fin B => i.val) he))
  · have he := reverse_budget s v b c r r hq' hp' hb' hc' horder
    omega

/-- The full-owner ratio implies both bounds needed for the
four-node groups and their singleton attachments. -/
theorem global_one_zero (b c : ℕ) (hb : 5≤b) (hs : b+2≤c) (hc : c<2*(b-1)) :
    let r := expected b c
    let u := 2*b-r
    let k := 2*r-3*b
    let R := r-c
    let J := 3*c-2*r
    k ≤ u → R < J → ComplexWitness b c r := by
  intro r u k R J hku hRJ
  obtain ⟨_,hk,_,hJ,hq,hb',hp,hc',hm,hsl⟩ := global_path_parameters b c hb hs hc
  change u*J ≤ 2*R*k at hm
  change 0<k at hk
  change 0<J at hJ
  have hD : J ≤ 2*R := by
    by_contra! he
    nlinarith [Nat.mul_le_mul_right J hku, Nat.mul_lt_mul_of_pos_right he hk]
  have hU : u < 2*k := by
    by_contra! he
    nlinarith [Nat.mul_le_mul_right J he, Nat.mul_lt_mul_of_pos_right hRJ hk]
  change r=3*u+2*k at hq
  change b=2*u+k at hb'
  change r=3*R+J at hp
  change c=2*R+J at hc'
  apply full_owner_witness
  exact one_zero_witness (u-k) (2*k-u) R (J-R) b c r
    (by omega) (by omega) (by omega) (by omega) (by omega) hsl

/-- Every unequal pair of Euclidean quotients, on the official bounded grid. -/
theorem all_unequal (b c : ℕ) (hb : 5≤b) (hs : b+2≤c) (hc : c<2*(b-1)) :
    let r := expected b c
    let u := 2*b-r
    let k := 2*r-3*b
    let R := r-c
    let J := 3*c-2*r
    u/k ≠ R/J → BoundedWitness b c r := by
  intro r u k R J hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact global_simple_floor_exact b c hb hs hc (.inl h)
  · by_cases hp : 0<R/J
    · exact global_simple_floor_exact b c hb hs hc (.inr (.inl ⟨h,hp⟩))
    have hku : k ≤ u := le_of_not_gt (by
      intro hl
      have e := Nat.div_eq_of_lt hl
      exact Nat.not_lt_zero _ (h.trans_eq e))
    have hJ : 0<J := (global_path_parameters b c hb hs hc).2.2.2.1
    have hRJ : R<J := lt_of_not_ge (fun he => hp (Nat.div_pos he hJ))
    exact bounded_of_complex (global_one_zero b c hb hs hc hku hRJ)

def EqualResidual (b c : ℕ) : Prop :=
  let r := expected b c
  let u := 2*b-r
  let k := 2*r-3*b
  let R := r-c
  let J := 3*c-2*r
  u/k=R/J ∧ u%k ≠ 0 ∧ R%J ≠ 0

theorem exact_of_equal_floor_gates
    (outside : ∀ b c : ℕ,5≤b → b+1<c → c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
      ¬ DirectSimpleCase b c → EqualResidual b c → ComplexWitness b c (expected b c))
    (unbalanced : ∀ b T q p : ℕ,NarrowChart b T q p →
      Unbalanced T p → Witness b T q p) : H2Exact := by
  apply exact_of_remaining_gates ?_ unbalanced
  intro b c hb hs hc hstrip hn
  have ho := outside b c hb hs hc hstrip hn
  let r := expected b c
  let u := 2*b-r
  let k := 2*r-3*b
  let R := r-c
  let J := 3*c-2*r
  have hnot : ¬ (u/k<R/J ∨ (R/J<u/k ∧ 0<R/J) ∨
      (u/k=R/J ∧ (u%k=0 ∨ R%J=0))) := fun h => hn (Or.inl h)
  by_cases he : u/k=R/J
  · exact ho ⟨he, fun e => hnot (.inr (.inr ⟨he,.inl e⟩)),
      fun e => hnot (.inr (.inr ⟨he,.inr e⟩))⟩
  · exact complex_of_bounded (all_unequal b c hb (by omega) hc he)

#print axioms all_unequal
#print axioms one_zero_witness
#print axioms global_one_zero
#print axioms exact_of_equal_floor_gates
end ResearchVerification.Friedland.RectH2.BinaryDetector
