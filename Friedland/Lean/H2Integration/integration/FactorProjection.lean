import AntiForm
import PoleRows

/-! The factorization in §1 of the common-pole proof, with the sign
determined by the orientation of readDiag. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments ActualSupportRank OrderedPathWitness
  PolynomialRightChart RegularRightChart ActualGenericCompletion
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 7300
variable {d a g b e:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "T" => OrderedPathWitness.balanced d b e

def leftFactor (w:ℂ) (L:Matrix (Output S) (Input S) ℂ) : Matrix (Fin g) (Fin a) ℂ :=
  fun o i => ∑ t:Fin (d+1), (-1:ℂ)^t.val * w^(3*t.val) *
    L (shortOut d o t.rev) (longIn d i 0)

def rightFactor (w:ℂ) (R:Matrix (Output T) (Input T) ℂ) : Matrix (Fin e) (Fin b) ℂ :=
  fun j u => ∑ l:Fin (d+1), (-1:ℂ)^l.val * w^(3*l.rev.val) *
    R (shortOut d j l) (longIn d u 0)

theorem factor (w:ℂ) (L:Matrix (Output S) (Input S) ℂ)
    (R:Matrix (Output T) (Input T) ℂ)
    (hl:CrossLaw L w) (hr:CrossLaw R w)
    (Z:Matrix (Fin a) (Fin e) ℂ) (o:Fin g) (u:Fin b) :
    detect d a g b e (L*(embed d g b Z).val*R) (o,u) =
      (leftFactor w L * Z * rightFactor w R) o u := by
  rw [detect_sum,Matrix.mul_apply (N:=rightFactor w R)]
  simp only [anti_product,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm,rightFactor,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [Matrix.mul_apply (M:=leftFactor w L),leftFactor,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t _
  rw [hl o i t.rev l.rev,hr j u l t]
  ring

theorem projected_joint {I : Type} [Fintype I]
    (L:I → Matrix (Output S) (Input S) ℂ) (lam:I→ℂ) (p:Param T→ℂ)
    (hp:MvPolynomial.eval p (jointRegular T lam)≠0)
    (hl:∀ i,CrossLaw (L i) (lam i)) (Z:Matrix (Fin a) (Fin e) ℂ)
    (o:Fin g) (u:Fin b) :
    screened S T L lam (screen d a g b e) p (coords d a g b e Z) (o,u) =
    ∑ i,(leftFactor (lam i) (L i) * Z *
        rightFactor (lam i) (actualPoleMoment T p (lam i))) o u := by
  have hw := ((joint_iff T lam p).mp hp).2
  unfold screened jointRepair
  rw [LinearMap.comp_apply,LinearMap.sum_apply,map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => factor (lam i) (L i)
    (actualPoleMoment T p (lam i)) (hl i) (prescribed_right p (lam i) (hw i)) Z o u
#print axioms factor
#print axioms projected_joint
end
end ResearchVerification.Friedland.RectH2.CommonFloor
