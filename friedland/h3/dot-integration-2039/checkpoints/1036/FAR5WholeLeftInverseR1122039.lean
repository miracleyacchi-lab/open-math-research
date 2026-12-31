import FAR5ActualArmTableDatR6MinBCMStageBlockRREFAssoc2039
import FAR5DedicatedRowMiR6MinBCM2039
import FAR5LiteralBlockIndicesV32039

open Matrix
namespace FACombo.R5
noncomputable section

/-- Literal scalar block order of the original R.5 gamma-weighted matrix.
The product P is not arbitrary data; the whole bridge below requires the
actual stack-of-dedicated-rows times concatenated-shared-kernels equality. -/
def weightedWholeR1122039 {K:Type*} [Mul K] {k L q d:ℕ}
    (hL:0<L) (hd:0<d) (γ:Matrix (Fin k) (Fin q) K)
    (P:Matrix (Fin (k*L)) (Fin (q*d)) K) :
    Matrix (Fin (k*L)) (Fin (q*d)) K :=
  fun i j=>γ ((blockEquiv k L hL).symm i).1 ((blockEquiv q d hd).symm j).1*P i j

variable {a b r q k p n0 W0 out E d L:ℕ} [Fact (Nat.Prime p)]
variable {marks:(Fin q⊕Fin k)↪Fin r}
variable {x:FACombo.ZRows r a} {y:FACombo.ZRows r b}
variable {radial:RestrictedRadialChart (n0:=n0) (W0:=W0) (out:=out) (e:=E)
    (castX (p:=p) x) (castY (p:=p) y)}
variable {R:Matrix (Fin W0) (Fin E) (ZMod p)}

/-- Stack the actual original dedicated A rows. -/
def wholeFactorLeftR1122039
    (A:OwnerArmTable2039 (L:=L) (d:=d) radial R (sharedMarks marks) (dedicatedMarks marks))
    (hL:0<L) : Matrix (Fin (k*L)) (Fin E) (ZMod p) :=
  fun i t=>A.dedicatedRREF ((blockEquiv k L hL).symm i).1 ((blockEquiv k L hL).symm i).2 t

/-- Concatenate the actual original shared kernel columns. -/
def wholeFactorRightR1122039
    (A:OwnerArmTable2039 (L:=L) (d:=d) radial R (sharedMarks marks) (dedicatedMarks marks))
    (hd:0<d) : Matrix (Fin E) (Fin (q*d)) (ZMod p) :=
  fun t j=>A.sharedKernel ((blockEquiv q d hd).symm j).1 t ((blockEquiv q d hd).symm j).2

theorem wholeFlatReadR1122039
    (A:OwnerArmTable2039 (L:=L) (d:=d) radial R (sharedMarks marks) (dedicatedMarks marks))
    (hR:radial.W=R) (G:FACombo.ZRows k q) (hL:0<L) (hd:0<d) :
    flatBlock hL hd (reducedCoupling radial.F (A.charts hR).B
      ((A.charts hR).mixedA A.dedicatedMix) (gamma (p:=p) G)) =
    weightedWholeR1122039 hL hd (gamma (p:=p) G)
      (wholeFactorLeftR1122039 A hL*wholeFactorRightR1122039 A hd) := by
  ext i j
  let i0 := (blockEquiv k L hL).symm i
  let j0 := (blockEquiv q d hd).symm j
  change reducedCoupling radial.F (A.charts hR).B
      ((A.charts hR).mixedA A.dedicatedMix) (gamma (p:=p) G) i0 j0 =
    gamma (p:=p) G i0.1 j0.1*(A.dedicatedRREF i0.1*A.sharedKernel j0.1) i0.2 j0.2
  exact A.reducedRead hR (gamma (p:=p) G) i0 j0

/-- Only two ordinary integer-certified products on the true old reduced
matrix per period suffice, instead of per-stage identities: first unweighted
A*B, then a rectangular left inverse of the original gamma-weighted matrix.
No assertion of a rank or any supplied arbitrary physical labels. -/
theorem part_of_actual_whole_leftInverseR1122039
    (A:OwnerArmTable2039 (L:=L) (d:=d) radial R (sharedMarks marks) (dedicatedMarks marks))
    (hR:radial.W=R) (G:FACombo.ZRows k q) (hL:0<L) (hd:0<d)
    (P:Matrix (Fin (k*L)) (Fin (q*d)) (ZMod p))
    (C:Matrix (Fin (q*d)) (Fin (k*L)) (ZMod p))
    (AB:wholeFactorLeftR1122039 A hL*wholeFactorRightR1122039 A hd=P)
    (leftInv:C*weightedWholeR1122039 hL hd (gamma (p:=p) G) P=1) :
    FACombo.Part a b r (q+k) k := by
  apply part_of_reduced_original_mixed marks G x y radial (A.charts hR) A.dedicatedMix
  apply inj_of_flatBlock hL hd
  have hinv : C*flatBlock hL hd (reducedCoupling radial.F (A.charts hR).B
      ((A.charts hR).mixedA A.dedicatedMix) (gamma (p:=p) G))=1 := by
    rw [wholeFlatReadR1122039 A hR G hL hd,AB]
    exact leftInv
  intro f g eq
  have z:=congrArg C.mulVec eq
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hinv,Matrix.one_mulVec,Matrix.one_mulVec] at z
  exact z

#print axioms wholeFlatReadR1122039
#print axioms part_of_actual_whole_leftInverseR1122039
end
end FACombo.R5
