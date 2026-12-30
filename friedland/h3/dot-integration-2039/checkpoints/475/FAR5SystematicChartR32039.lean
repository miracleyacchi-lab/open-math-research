import FAR5PivotKernelFromInverseV22039
import FAR5ReducedCouplingV22039

open Matrix
open scoped BigOperators
namespace FACombo.R5
noncomputable section
variable {K : Type*} [Field K]
variable {a b r q k e d L h : ℕ}

abbrev Cell (a b:ℕ) := Fin b×Fin a
abbrev Arm (a b:ℕ) := Fin a⊕Fin b

/-- Actual radial coefficient matrix in the original pair labels. -/
def radialRows (X:Fin r→Fin a→K) (Y:Fin r→Fin b→K) : Matrix (Fin r) (Cell a b) K :=
  fun t ij=>X t ij.2*Y t ij.1

/-- The two true owner-arm equations, before any choice of independent
rows. In particular the row coefficient is a real original x/y mark. -/
def armRows (X:Fin r→Fin a→K) (Y:Fin r→Fin b→K) (t:Fin r) : Matrix (Arm a b) (Cell a b) K :=
  fun i uv=>Sum.elim (fun j=>if uv.2=j then Y t uv.1 else 0)
    (fun j=>if uv.1=j then X t uv.2 else 0) i

/-- Literal selected-row/pivot inverses for one fixed modular mark
configuration. Radial chart is common for all shared owners. Separate
owner pivot charts only change coefficient coordinates of this SAME
radial chart. No matrix kernel/rank condition is postulated. -/
structure SystematicChart (X:Fin r→Fin a→K) (Y:Fin r→Fin b→K)
    (shared:Fin q↪Fin r) (dedicated:Fin k↪Fin r) where
  radialSelection : Fin h↪Fin r
  radialSplit : Fin h⊕Fin e≃Cell a b
  radialInverse : Matrix (Fin h) (Fin h) K
  radialInv : radialInverse*pivotBlock ((radialRows X Y).submatrix radialSelection id) radialSplit=1
  sharedSelection : Fin q→(Fin L↪Arm a b)
  sharedSplit : Fin q→(Fin L⊕Fin d≃Fin e)
  sharedInverse : Fin q→Matrix (Fin L) (Fin L) K
  sharedInv : ∀j,sharedInverse j*pivotBlock
    (((armRows X Y (shared j)).submatrix (sharedSelection j) id)*
      kernelChart ((radialRows X Y).submatrix radialSelection id) radialSplit radialInverse)
    (sharedSplit j)=1
  dedicatedSelection : Fin k→(Fin L↪Arm a b)

namespace SystematicChart
variable {X:Fin r→Fin a→K} {Y:Fin r→Fin b→K}
  {shared:Fin q↪Fin r} {dedicated:Fin k↪Fin r}
variable (C : SystematicChart (h:=h) (e:=e) (d:=d) (L:=L) X Y shared dedicated)

def F : Matrix (Cell a b) (Fin e) K := kernelChart ((radialRows X Y).submatrix C.radialSelection id) C.radialSplit C.radialInverse
def sharedArms (j:Fin q) : Matrix (Fin L) (Cell a b) K := (armRows X Y (shared j)).submatrix (C.sharedSelection j) id
def B (j:Fin q) : Matrix (Fin e) (Fin d) K := kernelChart (C.sharedArms j*C.F) (C.sharedSplit j) (C.sharedInverse j)
def A (i:Fin k) : Matrix (Fin L) (Cell a b) K := (armRows X Y (dedicated i)).submatrix (C.dedicatedSelection i) id

theorem shared_cover (j:Fin q) (f:Cell a b→K)
    (rad:(radialRows X Y).mulVec f=0) (own:(armRows X Y (shared j)).mulVec f=0) :
    ∃z:Fin d→K,(C.F*C.B j).mulVec z=f := by
  classical
  let w : Fin e→K := fun v=>f (C.radialSplit (.inr v))
  have hw : C.F.mulVec w=f := kernelChart_selected_cover (radialRows X Y) C.radialSelection C.radialSplit
    C.radialInverse C.radialInv f rad
  have hown : (C.sharedArms j).mulVec f=0 := by
    funext i
    exact congrFun own (C.sharedSelection j i)
  have hproj : (C.sharedArms j*C.F).mulVec w=0 := by
    rw [←Matrix.mulVec_mulVec,hw]
    exact hown
  let z : Fin d→K := fun v=>w (C.sharedSplit j (.inr v))
  have hz : (C.B j).mulVec z=w := kernelChart_cover (C.sharedArms j*C.F) (C.sharedSplit j)
    (C.sharedInverse j) (C.sharedInv j) w hproj
  exact ⟨z,by rw [←Matrix.mulVec_mulVec,hz,hw]⟩

/-- The original shared marked unknowns vanish under the actual reduced
coupling test. Dedicated selected rows are restrictions of their genuine
arm maps. Thus no full-size direct equation matrix is needed. -/
theorem systematic_zero (γ : Matrix (Fin k) (Fin q) K) (f : Fin q→Cell a b→K)
    (rad : ∀j,(radialRows X Y).mulVec (f j)=0)
    (own : ∀j,(armRows X Y (shared j)).mulVec (f j)=0)
    (blend : ∀i,(armRows X Y (dedicated i)).mulVec (∑j,γ i j • f j)=0)
    (inj : Function.Injective (reducedCoupling C.F C.B C.A γ).mulVec) : ∀j,f j=0 := by
  apply reducedCoupling_zero C.F C.B C.A γ f (fun j=>C.shared_cover j (f j) (rad j) (own j))
  · intro i
    funext l
    exact congrFun (blend i) (C.dedicatedSelection i l)
  · exact inj

#print axioms shared_cover
#print axioms systematic_zero
end SystematicChart
end
end FACombo.R5
