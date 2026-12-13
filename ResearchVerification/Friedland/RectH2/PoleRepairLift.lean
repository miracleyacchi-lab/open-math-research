import ResearchVerification.Friedland.RectH2.RationalPoleProjection
import ResearchVerification.Friedland.RectH2.MatrixPencilLift
import ResearchVerification.Friedland.RectH2.GeneralDirectionLift
import ResearchVerification.Friedland.RectH2.GroupedPathKernel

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

#print axioms free_projected_paired
#print axioms divided_direction_add
#print axioms base_direction_weight
#print axioms exists_tangent_of_projected_repair
end ResearchVerification.Friedland.RectH2.PoleRepairLift
