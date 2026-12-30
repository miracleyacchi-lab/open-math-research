import FAR5RestrictedRadialMinV22039

open Matrix
open scoped BigOperators
namespace FACombo.R5
noncomputable section
variable {K : Type*} [Field K]
variable {a b r q k E d L : ℕ}
variable {X:Fin r→Fin a→K} {Y:Fin r→Fin b→K}
variable (F : Matrix (Cell a b) (Fin E) K) (shared : Fin q↪Fin r) (dedicated : Fin k↪Fin r)

/-- One already constructed actual common radial chart, and literal
selected pivot inverses of the actual shared-owner arm matrices on it.
All dedicated arm rows are chosen original physical coordinates. -/
structure ArmCharts where
  sharedSelection : Fin q→(Fin L↪Arm a b)
  split : Fin q→(Fin L⊕Fin d≃Fin E)
  inverse : Fin q→Matrix (Fin L) (Fin L) K
  inverseEq : ∀j,inverse j*pivotBlock (((armRows X Y (shared j)).submatrix (sharedSelection j) id)*F) (split j)=1
  dedicatedSelection : Fin k→(Fin L↪Arm a b)

namespace ArmCharts
variable {F shared dedicated} (C : ArmCharts (L:=L) (d:=d) (X:=X) (Y:=Y) F shared dedicated)

def sharedArms (j:Fin q) : Matrix (Fin L) (Cell a b) K := (armRows X Y (shared j)).submatrix (C.sharedSelection j) id
def B (j:Fin q) : Matrix (Fin E) (Fin d) K := kernelChart (C.sharedArms j*F) (C.split j) (C.inverse j)
def A (i:Fin k) : Matrix (Fin L) (Cell a b) K := (armRows X Y (dedicated i)).submatrix (C.dedicatedSelection i) id

theorem sharedCover (j:Fin q) (f:Cell a b→K)
    (chart:∃w:Fin E→K,F.mulVec w=f) (own:(armRows X Y (shared j)).mulVec f=0) :
    ∃z:Fin d→K,(F*C.B j).mulVec z=f := by
  obtain ⟨w,hw⟩:=chart
  have hown : (C.sharedArms j).mulVec f=0 := by
    funext i
    exact congrFun own (C.sharedSelection j i)
  have hproj : (C.sharedArms j*F).mulVec w=0 := by
    rw [←Matrix.mulVec_mulVec,hw]
    exact hown
  let z : Fin d→K:=fun v=>w (C.split j (.inr v))
  have hz : (C.B j).mulVec z=w := kernelChart_cover (C.sharedArms j*F) (C.split j)
    (C.inverse j) (C.inverseEq j) w hproj
  exact ⟨z,by rw [←Matrix.mulVec_mulVec,hz,hw]⟩

/-- Original M.2 coupled marked forms vanish from the actually reduced
(25) injection. Radial chart cover is consumed from the real coordinate
restriction theorem; no extra independent tensor witness remains. -/
theorem zero (γ:Matrix (Fin k) (Fin q) K) (f:Fin q→Cell a b→K)
    (rad : ∀j,∃w:Fin E→K,F.mulVec w=f j)
    (own : ∀j,(armRows X Y (shared j)).mulVec (f j)=0)
    (blend : ∀i,(armRows X Y (dedicated i)).mulVec (∑j,γ i j • f j)=0)
    (inj:Function.Injective (reducedCoupling F C.B C.A γ).mulVec) : ∀j,f j=0 := by
  apply reducedCoupling_zero F C.B C.A γ f (fun j=>C.sharedCover j (f j) (rad j) (own j))
  · intro i
    funext l
    exact congrFun (blend i) (C.dedicatedSelection i l)
  · exact inj

#print axioms sharedCover
#print axioms zero
end ArmCharts
end
end FACombo.R5
