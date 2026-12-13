import ResearchVerification.Friedland.RectH2.RationalPoleProjection
import ResearchVerification.Friedland.RectH2.MatrixPencilLift
import ResearchVerification.Friedland.RectH2.GeneralDirectionLift
import ResearchVerification.Friedland.RectH2.GroupedPathKernel
import ResearchVerification.Friedland.RectH2.ChartFactorBases

/-! Canonical rectangular paper, §5: compose the two finite deformation
steps with the actual normal directions. This is a transfer lemma,
not a claim that the joint pole prescription or secondary rank has
already been established. The original residual factorization and
shared diagonal tests remain explicit. -/
namespace ResearchVerification.Friedland.RectH2.PoleRepairLift

open Matrix WeightedMoments ActualPathBlocks ActualNormalProjection
open scoped BigOperators

section FreeMoments
variable {G H N O : Type}
  [Fintype G] [Fintype H] [Fintype N] [Fintype O]
  [DecidableEq G] [DecidableEq H] [DecidableEq N] [DecidableEq O]

/-- The free left projection of the paper has EXACTLY the old
Laurent insertion map whenever its four prescribed moments agree.
This permits the free coefficients used for the pole prescription. -/
theorem free_projected_paired
    (s : G → ℕ) (t : H → ℕ)
    (x : N → ℂ) (y : O → ℂ) (alpha : N → G → ℂ) (beta : O → H → ℂ)
    (V : Matrix (Index s 1) N ℂ) (W : Matrix (Index t 0) O ℂ)
    (hV : V*evaluation s 1 x alpha=1)
    (hW : W*evaluation t 0 y beta=1)
    (hx : ∀ n,x n≠0) (hy : ∀ o,y o≠0)
    (F : Matrix (Output s) (Index s 1) ℂ)
    (h0 : ∀ o i,F o (colIndex s 1 i)=0)
    (h1 : ∀ o i,F o (oneIndex s 1 i)=0)
    (hm : ∀ o i,F o (rowIndex s 1 (low s i))=
      (if o=low s i then 1 else 0))
    (h2 : ∀ o i,F o (rowIndex s 1 (high s i))=
      (if o=high s i then 1 else 0))
    (X : Matrix (Input s) (Output t) ℂ) :
    (F*V)*LaurentProjection.laurentWeight x y
      (columns s 1 x alpha*X*projection t 0 W)*columns t 0 y beta=
      paired s t X := by
  obtain ⟨hL0,hL1,hLm,hL2⟩ :=
    RationalPoleProjection.free_preserves_moments s x alpha V hV hx F h0 h1 hm h2
  rw [LaurentProjection.two_surviving_terms
    (F*V) (columns s 1 x alpha) X (projection t 0 W)
    (columns t 0 y beta) x y hL0 hL1
    (moment_zero t 0 y beta W hW) (moment_one t 0 y beta W hW)]
  rw [hL2,hLm,moment_two t 0 y beta W hW,moment_inverse t 0 y beta W hW hy]
  change selector (high s)*X*selector (high t)+
    selector (low s)*X*selector (low t)=_
  exact add_comm _ _

end FreeMoments

section Direction
variable {N O : Type}

/-- Linearity in the actual direction, including at shared nodes
where the divided difference uses Lean's total division. -/
theorem divided_direction_add (d : O → N) (x w v : N → ℂ)
    (eta : ℂ) (M : Matrix N O ℂ) :
    dividedWeight d x (fun n => w n+eta*v n) M =
      dividedWeight d x w M+eta • dividedWeight d x v M := by
  ext n o
  simp only [dividedWeight,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    div_eq_mul_inv]
  ring

theorem base_direction_weight (d : O → N) (x : N → ℂ)
    (hx : Function.Injective x) (hn : ∀ n,x n≠0)
    (M : Matrix N O ℂ) (hd : ∀ o,M (d o) o=0) :
    dividedWeight d x (ConormalElimination.direction x) M =
      LaurentProjection.laurentWeight x (x ∘ d) M := by
  have he : ∀ n o,x n=(x ∘ d) o → M n o=0 := by
    intro n o h
    have hnd : n=d o := hx h
    rw [hnd]
    exact hd o
  exact LaurentProjection.actual_weight x (x ∘ d) M hn
    (fun o => hn (d o)) he

end Direction

section Linear
variable {N O I J U V : Type}
  [Fintype N] [Fintype O] [Fintype U] [Fintype V]

/-- Repair acts on the actual lifted matrix A X B, with the original
left and right projections. No independent entries are postulated. -/
noncomputable def repairLin (P : Matrix I N ℂ) (Q : Matrix O J ℂ)
    (A : Matrix N U ℂ) (B : Matrix V O ℂ) (d : O → N) (x w : N → ℂ) :
    Matrix U V ℂ →ₗ[ℂ] Matrix I J ℂ where
  toFun X := P*dividedWeight d x w (A*X*B)*Q
  map_add' X Y := by
    simp only [Matrix.mul_add,Matrix.add_mul,GeneralDirectionLift.divided_add]
  map_smul' c X := by
    simp only [Matrix.mul_smul,Matrix.smul_mul,
      GeneralDirectionLift.divided_smul,RingHom.id_apply]

/-- Shared tests are literally the original owner-label diagonal. -/
noncomputable def diagonalLin (A : Matrix N U ℂ) (B : Matrix V O ℂ)
    (d : O → N) : Matrix U V ℂ →ₗ[ℂ] (O → ℂ) where
  toFun X o := (A*X*B) (d o) o
  map_add' X Y := by
    funext o
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Pi.add_apply]
  map_smul' c X := by
    funext o
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,
      Pi.smul_apply,RingHom.id_apply]

end Linear

section Lift
variable {N O I J U V K L R : Type}
  [Fintype N] [Fintype O] [Fintype I] [Fintype J]
  [Fintype U] [Fintype V] [Fintype K] [Fintype L] [Fintype R]
  [DecidableEq N] [DecidableEq O] [DecidableEq L] [DecidableEq R]

/-- Original two-stage lift. A and B are bases of the actual conic
moment kernels, T0 is the original Laurent map on those bases,
C0 kills its image, and the projected repair and shared diagonal
separate the remaining kernel. Once these exact hypotheses hold,
the true partial Segre tangent spans at finite nonzero parameters. -/
theorem exists_tangent_of_projected_repair
    (P : Matrix I N ℂ) (Q : Matrix O J ℂ)
    (A : Matrix N U ℂ) (B : Matrix V O ℂ)
    (own : N → Bool) (d : O → N) (hown : ∀ o,own (d o)=true)
    (x w : N → ℂ) (hx : Function.Injective x) (hn : ∀ n,x n≠0)
    (y : N → L → ℂ) (z : N → R → ℂ)
    (hP : P*ConormalElimination.leftFactors y=0)
    (hQ : ConormalElimination.rightFactors d z*Q=0)
    (Y : Matrix L N ℂ) (Z : Matrix O R ℂ)
    (hY : Y*ConormalElimination.leftFactors y=1)
    (hZ : ConormalElimination.rightFactors d z*Z=1)
    (hfactor : ∀ M : Matrix N O ℂ,
      P*M=0 → M*Q=0 → P*diagonal x*M=0 →
      M*diagonal (x ∘ d)*Q=0 →
      ∃ X : Matrix U V ℂ,M=A*X*B)
    (T0 : Matrix U V ℂ →ₗ[ℂ] Matrix I J ℂ)
    (hT0 : ∀ X,T0 X=P*LaurentProjection.laurentWeight x (x ∘ d) (A*X*B)*Q)
    (C0 : Matrix I J ℂ →ₗ[ℂ] (K → ℂ))
    (hCA : ∀ X,C0 (T0 X)=0)
    (hbase : ∀ X : Matrix U V ℂ,T0 X=0 →
      C0 (repairLin P Q A B d x w X)=0 → diagonalLin A B d X=0 → X=0) :
    ∃ eta eps : ℂ,eta≠0 ∧ eps≠0 ∧
      PartialTangent.At own
        (LoewnerNormal.conic x (fun n => x n^2+
          eps*(ConormalElimination.direction x n+eta*w n))) y z := by
  obtain ⟨eta,hEta,hKill⟩ := MatrixPencilLift.projected_matrix_pencil
    T0 (repairLin P Q A B d x w) C0 (diagonalLin A B d) hCA hbase
  let v : N → ℂ := fun n => ConormalElimination.direction x n+eta*w n
  have hk : ∀ M : Matrix N O ℂ,
      P*M=0 → M*Q=0 → P*diagonal x*M=0 →
      M*diagonal (x ∘ d)*Q=0 → P*dividedWeight d x v M*Q=0 →
      (∀ o,M (d o) o=0) → M=0 := by
    intro M h0 h1 h2 h3 h4 hd
    obtain ⟨X,hX⟩ := hfactor M h0 h1 h2 h3
    have hD : diagonalLin A B d X=0 := by
      funext o
      change (A*X*B) (d o) o=0
      rw [← hX]
      exact hd o
    have heq : dividedWeight d x v M =
        LaurentProjection.laurentWeight x (x ∘ d) M+
          eta • dividedWeight d x w M := by
      change dividedWeight d x
        (fun n => ConormalElimination.direction x n+eta*w n) M=_
      rw [divided_direction_add,base_direction_weight d x hx hn M hd]
    rw [heq,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,hX] at h4
    have hPencil : T0 X+eta • repairLin P Q A B d x w X=0 := by
      rw [hT0]
      exact h4
    have hz := hKill X hPencil hD
    rw [hX,hz,Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨eps,hEps,hSpan⟩ :=
    GeneralDirectionLift.exists_actual_tangent P Q own d hown x v hx
      y z hP hQ Y Z hY hZ hk
  exact ⟨eta,eps,hEta,hEps,hSpan⟩

end Lift

section ActualChartLift

open Module ChartFactorBases
variable {G H : Type} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]

/-- The original selected evaluation columns are the exact kernel of
the corrected left stacked projection. The four moment equations
still give the same containment; the full 2L rank gives equality. -/
theorem free_exact_left_kernel (s : G → ℕ)
    (x : Index s 1 → ℂ) (alpha : Index s 1 → G → ℂ)
    (V : Matrix (Index s 1) (Index s 1) ℂ)
    (hV : V*evaluation s 1 x alpha=1)
    (F : Matrix (Output s) (Index s 1) ℂ)
    (h0 : ∀ o i,F o (colIndex s 1 i)=0)
    (h1 : ∀ o i,F o (oneIndex s 1 i)=0)
    (hr : (FiniteDeformation.stack (F*V) (F*V*diagonal x)).rank=
      2*Fintype.card (Output s)) :
    LinearMap.ker (FiniteDeformation.stack (F*V) (F*V*diagonal x)).mulVecLin =
      LinearMap.range (columns s 1 x alpha).mulVecLin := by
  classical
  let A := (FiniteDeformation.stack (F*V) (F*V*diagonal x)).mulVecLin
  let B := (columns s 1 x alpha).mulVecLin
  have h0' : (F*V)*columns s 1 x alpha=0 := by
    change (F*V)*(evaluation s 1 x alpha).submatrix id (colIndex s 1)=0
    rw [free_select_columns s x alpha V hV F]
    ext o i
    exact h0 o i
  have h1' : (F*V)*diagonal x*columns s 1 x alpha=0 := by
    rw [RationalPoleProjection.free_selected_moment s x alpha V hV F x
      (oneIndex s 1) (fun n i => eval_one s 1 x alpha n i)]
    ext o i
    exact h1 o i
  have hAB : FiniteDeformation.stack (F*V) (F*V*diagonal x)*columns s 1 x alpha=0 :=
    stack_mul_zero _ _ _ h0' h1'
  have hsub : LinearMap.range B≤LinearMap.ker A := by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (FiniteDeformation.stack (F*V) (F*V*diagonal x)).mulVec
      ((columns s 1 x alpha).mulVec v)=0
    rw [Matrix.mulVec_mulVec,hAB,Matrix.zero_mulVec]
  have hA : finrank ℂ (LinearMap.range A)=2*Fintype.card (Output s) := hr
  have hB : finrank ℂ (LinearMap.range B)=Fintype.card (Input s) := by
    rw [LinearMap.finrank_range_of_inj (LeftKernel.columns_injective s 1 x alpha V hV),
      Module.finrank_fintype_fun_eq_card]
  have H := A.finrank_range_add_finrank_ker
  rw [hA,Module.finrank_fintype_fun_eq_card,LeftKernel.left_cardinality] at H
  exact (Submodule.eq_of_le_of_finrank_eq hsub (by omega)).symm

/-- The original free-moment chart and both finite deformations
for an arbitrary actual direction on the left labels. Only the
four required moment prescriptions and full stacked rank enter;
in particular the zero-length low groups retain both free
coefficients. This supports simultaneous poles and donor values. -/
theorem spans_of_free_direction_chart (s : G → ℕ) (t : H → ℕ)
    (own : Index s 1 → Bool) (d : Index t 0 → Index s 1)
    (hown : ∀ o,own (d o)=true)
    (x : Index s 1 → ℂ) (hx : Function.Injective x) (hn : ∀ n,x n≠0)
    (alpha : Index s 1 → G → ℂ) (beta : Index t 0 → H → ℂ)
    (V : Matrix (Index s 1) (Index s 1) ℂ)
    (W : Matrix (Index t 0) (Index t 0) ℂ)
    (hV : V*evaluation s 1 x alpha=1)
    (hW : W*evaluation t 0 (x ∘ d) beta=1)
    (F : Matrix (Output s) (Index s 1) ℂ)
    (h0 : ∀ o i,F o (colIndex s 1 i)=0)
    (h1 : ∀ o i,F o (oneIndex s 1 i)=0)
    (hm : ∀ o i,F o (rowIndex s 1 (low s i))=if o=low s i then 1 else 0)
    (h2 : ∀ o i,F o (rowIndex s 1 (high s i))=if o=high s i then 1 else 0)
    (hr : (FiniteDeformation.stack (F*V) (F*V*diagonal x)).rank=
      2*Fintype.card (Output s))
    (w : Index s 1 → ℂ)
    {K : Type} [Fintype K]
    (C0 : Matrix (Output s) (Input t) ℂ →ₗ[ℂ] (K → ℂ))
    (hCA : ∀ X,C0 (paired s t X)=0)
    (hsep : ∀ X : Matrix (Input s) (Output t) ℂ,paired s t X=0 →
      C0 (repairLin (F*V) (columns t 0 (x ∘ d) beta)
        (columns s 1 x alpha) (projection t 0 W) d x w X)=0 →
      (∀ o,(columns s 1 x alpha*X*projection t 0 W) (d o) o=0) → X=0)
    (hd : Function.Injective d) :
    PartialTangent.Spans (I:=Fin 3) (J:=Output s ⊕ Input s)
      (K:=Output t ⊕ Input t) own := by
  classical
  let y := x ∘ d
  let P := F*V
  let Q := columns t 0 y beta
  let A := columns s 1 x alpha
  let B := projection t 0 W
  obtain ⟨Y,L,hPY,hLY⟩ := full_stack_left_factors s x P hr
  obtain ⟨Z,R,hZQ,hZR⟩ := right_factors t y beta W hW
  let zfull : Index s 1 → (Output t ⊕ Input t) → ℂ :=
    fun n k => if h : ∃ o,d o=n then Z k (Classical.choose h) else 0
  have hZ : ConormalElimination.rightFactors d zfull=Z := by
    ext k o
    change zfull (d o) k=Z k o
    have hex : ∃ o',d o'=d o := ⟨o,rfl⟩
    dsimp only [zfull]
    rw [dif_pos hex]
    exact congrArg (fun j => Z k j) (hd (Classical.choose_spec hex))
  have hP : P*ConormalElimination.leftFactors Y=0 := hPY
  have hQ : ConormalElimination.rightFactors d zfull*Q=0 := by
    rw [hZ]
    exact hZQ
  have hL : L*ConormalElimination.leftFactors Y=1 := hLY
  have hR : ConormalElimination.rightFactors d zfull*R=1 := by
    rw [hZ]
    exact hZR
  have hkerL := free_exact_left_kernel s x alpha V hV F h0 h1 hr
  have hkerR := RightStackedRank.exact_right_kernel t y beta W
    (Equiv.refl (Index t 0)) hW
  have hI := LeftKernel.columns_left_inverse s 1 x alpha V hV
  have H := RightStackedRank.selected_inverse t y beta W hW
    (rowIndex t 0) (row_injective t 0)
  have hJ : ((evaluation t 0 y beta).submatrix id (rowIndex t 0)).transpose *
      B.transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one,projection,B] using
      congrArg (fun M : Matrix (Output t) (Output t) ℂ => M.transpose) H
  have hfactor : ∀ M : Matrix (Index s 1) (Index t 0) ℂ,
      P*M=0 → M*Q=0 → P*diagonal x*M=0 → M*diagonal y*Q=0 →
      ∃ X : Matrix (Input s) (Output t) ℂ,M=A*X*B := by
    intro M hM0 hM1 hM2 hM3
    have hPM : FiniteDeformation.stack P (P*diagonal x)*M=0 :=
      stack_mul_zero _ _ M hM0 hM2
    have hQM : RightStackedRank.rightStack t y beta*M.transpose=0 := by
      rw [right_stack_eq]
      apply stack_mul_zero
      · simpa only [Matrix.transpose_mul,Matrix.transpose_zero] using
          congrArg (fun M' : Matrix (Index s 1) (Input t) ℂ => M'.transpose) hM1
      · simpa only [Matrix.transpose_mul,Matrix.diagonal_transpose,
          Matrix.transpose_zero,← Matrix.mul_assoc] using
          congrArg (fun M' : Matrix (Index s 1) (Input t) ℂ => M'.transpose) hM3
    obtain ⟨X,hX⟩ := ResidualFactorization.factor_of_stacked
      (FiniteDeformation.stack P (P*diagonal x))
      (RightStackedRank.rightStack t y beta) A B.transpose
      (V.submatrix (colIndex s 1) id)
      ((evaluation t 0 y beta).submatrix id (rowIndex t 0)).transpose
      M hI hJ hkerL hkerR hPM hQM
    exact ⟨X,by simpa only [Matrix.transpose_transpose] using hX⟩
  let T0 := GroupedPathKernel.pairedLin s t
  have hT0 : ∀ X,T0 X=P*LaurentProjection.laurentWeight x y (A*X*B)*Q := by
    intro X
    exact (free_projected_paired s t x y alpha beta V W hV hW hn
      (fun o => hn (d o)) F h0 h1
      hm h2 X).symm
  have hbase : ∀ X : Matrix (Input s) (Output t) ℂ,T0 X=0 →
      C0 (repairLin P Q A B d x w X)=0 → diagonalLin A B d X=0 → X=0 := by
    intro X hX hp hD
    have hdiag (o : Index t 0) : (A*X*B) (d o) o=0 := congrFun hD o
    exact hsep X hX hp hdiag
  obtain ⟨eta,eps,_,_,hspan⟩ := exists_tangent_of_projected_repair
    P Q A B own d hown x w hx hn Y zfull hP hQ L R hL hR hfactor
      T0 hT0 C0 hCA hbase
  exact ⟨_,_,_,hspan⟩

/-- Form the actual free-left and standard-right factor bases and
apply both finite deformations. The projected pole equation and
the shared diagonal must separate the old paired-path kernel at
the SAME chart. This theorem consumes that geometric condition
and produces an actual partial tangent span, not a rank surrogate. -/
theorem spans_of_free_pole_chart (s : G → ℕ) (t : H → ℕ)
    (own : Index s 1 → Bool) (d : Index t 0 → Index s 1)
    (hown : ∀ o,own (d o)=true)
    (x : Index s 1 → ℂ) (hx : Function.Injective x) (hn : ∀ n,x n≠0)
    (alpha : Index s 1 → G → ℂ) (beta : Index t 0 → H → ℂ)
    (V : Matrix (Index s 1) (Index s 1) ℂ)
    (W : Matrix (Index t 0) (Index t 0) ℂ)
    (hV : V*evaluation s 1 x alpha=1)
    (hW : W*evaluation t 0 (x ∘ d) beta=1)
    (F : Matrix (Output s) (Index s 1) ℂ)
    (hrow : ∀ o k,F o (rowIndex s 1 k)=if o=k then 1 else 0)
    (h0 : ∀ o i,F o (colIndex s 1 i)=0)
    (h1 : ∀ o i,F o (oneIndex s 1 i)=0)
    (hr : (FiniteDeformation.stack (F*V) (F*V*diagonal x)).rank=
      2*Fintype.card (Output s))
    (lam : ℂ) (hl : ∀ n,x n≠lam)
    {K : Type} [Fintype K]
    (C0 : Matrix (Output s) (Input t) ℂ →ₗ[ℂ] (K → ℂ))
    (hCA : ∀ X,C0 (paired s t X)=0)
    (hsep : ∀ X : Matrix (Input s) (Output t) ℂ,paired s t X=0 →
      C0 (((F*V)*diagonal (fun n => (x n-lam)⁻¹)*columns s 1 x alpha)*X*
        (projection t 0 W*diagonal (fun o => (x (d o)-lam)⁻¹)*
          columns t 0 (x ∘ d) beta))=0 →
      (∀ o,(columns s 1 x alpha*X*projection t 0 W) (d o) o=0) → X=0)
    (hd : Function.Injective d) :
    PartialTangent.Spans (I:=Fin 3) (J:=Output s ⊕ Input s)
      (K:=Output t ⊕ Input t) own := by

  classical
  apply spans_of_free_direction_chart s t own d hown x hx hn alpha beta V W
    hV hW F h0 h1 (fun o i => hrow o (low s i)) (fun o i => hrow o (high s i))
    hr (fun n => (x n-lam)⁻¹) C0 hCA ?_ hd
  intro X hX hp hdiag
  let A := columns s 1 x alpha
  let B := projection t 0 W
  let y := x ∘ d
  have hcoinc (n : Index s 1) (o : Index t 0) (he : x n=y o) :
      (A*X*B) n o=0 := by
    have hno : n=d o := hx he
    rw [hno]
    exact hdiag o
  have hpole : dividedWeight d x (fun n => (x n-lam)⁻¹) (A*X*B)=
      -RationalPoleProjection.poleWeight x y lam (A*X*B) :=
    RationalPoleProjection.divided_pole_weight x y lam (A*X*B) hl
      (fun o => hl (d o)) hcoinc
  change C0 ((F*V)*dividedWeight d x (fun n => (x n-lam)⁻¹)
    (A*X*B)*columns t 0 y beta)=0 at hp
  rw [hpole,Matrix.mul_neg,Matrix.neg_mul,map_neg,neg_eq_zero] at hp
  rw [RationalPoleProjection.project_pole (F*V) A X B
    (columns t 0 y beta) x y lam] at hp
  exact hsep X hX hp hdiag

end ActualChartLift

#print axioms free_exact_left_kernel
#print axioms spans_of_free_direction_chart
#print axioms spans_of_free_pole_chart
#print axioms free_projected_paired
#print axioms divided_direction_add
#print axioms base_direction_weight
#print axioms exists_tangent_of_projected_repair
end ResearchVerification.Friedland.RectH2.PoleRepairLift
