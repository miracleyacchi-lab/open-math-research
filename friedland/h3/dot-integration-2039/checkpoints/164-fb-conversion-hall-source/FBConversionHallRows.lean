import FBAutoHallRows

/- SOURCE ONLY UNTESTED. Same accepted minimal q,p and initial score capacities;
clip rowwise conversion of d U capacity to one V. Directly check literal
original row/Hall conditions on new data. Positive only, no new cut. -/
namespace RectangularH3.DotFBWeighted
open Finset
open scoped BigOperators

def conversionAmount (a n E j level:ℕ) (i:Fin (n+1)):ℕ :=
  let q:=autoQ n E j
  let p:=autoP n j
  let u:=autoU a n E j
  let v:=autoV a n E j
  min level (min (u i / q 0) (q i-p i-v i))

def convertedU (a n E j level:ℕ):Fin (n+1)→ℕ :=
  fun i=>autoU a n E j i-autoQ n E j 0*conversionAmount a n E j level i

def convertedV (a n E j level:ℕ):Fin (n+1)→ℕ :=
  fun i=>autoV a n E j i+conversionAmount a n E j level i

@[simp] theorem conversionAmount_zero (a n E j level:ℕ):
    conversionAmount a n E j level 0=0 := by
  simp [conversionAmount,autoU,scoreU]

@[simp] theorem convertedU_zero (a n E j level:ℕ):
    convertedU a n E j level 0=0 := by
  simp [convertedU,autoU,scoreU]

@[simp] theorem convertedV_zero (a n E j level:ℕ):
    convertedV a n E j level 0=0 := by
  simp [convertedV,autoV,scoreV]

def convertedHallRowsTest (a n E j level:ℕ):Prop :=
  let q:=autoQ n E j
  let p:=autoP n j
  let d:=q 0
  let u:=convertedU a n E j level
  let v:=convertedV a n E j level
  0<n ∧ n+1≤E+j+1 ∧ j≤n ∧ 1≤a-(j+1) ∧
  (∀i:Fin (n+1),u i+v i≤a-(j+1)) ∧
  (∀i:Fin (n+1),i≠0→p i+v i≤q i ∧ p i≤j ∧ p i+u i+v i+d≤a ∧
    p i+u i+v i+1+(j+1+v i-q i)*(d-1)≤a) ∧
  finiteBalancedHallTest (a-(j+1)) d j u v

theorem convertedHallRowsTest_sound (a n E j level:ℕ) (hit:convertedHallRowsTest a n E j level) :
    HallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j)
      (convertedU a n E j level) (convertedV a n E j level) := by
  obtain ⟨hn,hT,hj,hm,fit,rows,hall⟩:=hit
  obtain ⟨_,qt,qbound⟩:=balancedHeightRows_spec n (E+j+1) hn hT
  obtain ⟨p0,pt,_⟩:=balancedPaymentRows_spec n j hn hj
  exact ⟨hm,(qbound 0).1,(fun i=>(qbound i).1),(fun i=>(qbound i).2),
    p0,convertedU_zero _ _ _ _ ,convertedV_zero _ _ _ _,qt,pt.symm.le,fit,rows,
    (finiteBalancedHallTest_iff _ _ _ _ _).mp hall⟩

def convertedHallRowsDecidable (a n E j level:ℕ):Decidable (convertedHallRowsTest a n E j level) := by
  unfold convertedHallRowsTest finiteBalancedHallTest
  infer_instance

def convertedHallRowsCheck (a n E j level:ℕ):Bool :=
  @decide (convertedHallRowsTest a n E j level) (convertedHallRowsDecidable a n E j level)

theorem convertedHallRowsCheck_sound (a n E j level:ℕ) (hit:convertedHallRowsCheck a n E j level=true) :
    HallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j)
      (convertedU a n E j level) (convertedV a n E j level) := by
  apply convertedHallRowsTest_sound
  unfold convertedHallRowsCheck at hit
  exact @of_decide_eq_true (convertedHallRowsTest a n E j level) (convertedHallRowsDecidable a n E j level) hit

/-- Two fixed conversion choices only, unit and saturated level <=a.
Original minimal auto check remains a separate accepted branch. -/
def conversionHallRowsCheck (a n E j:ℕ):Bool :=
  ([1,a]:List ℕ).any fun level=>convertedHallRowsCheck a n E j level

theorem conversionHallRowsCheck_sound (a n E j:ℕ) (hit:conversionHallRowsCheck a n E j=true) :
    ∃level:ℕ, HallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j)
      (convertedU a n E j level) (convertedV a n E j level) := by
  unfold conversionHallRowsCheck at hit
  obtain ⟨level,_,h⟩:=List.any_eq_true.mp hit
  exact ⟨level,convertedHallRowsCheck_sound _ _ _ _ _ h⟩

end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.conversionAmount_zero
#print axioms RectangularH3.DotFBWeighted.convertedU_zero
#print axioms RectangularH3.DotFBWeighted.convertedV_zero
#print axioms RectangularH3.DotFBWeighted.convertedHallRowsTest_sound
#print axioms RectangularH3.DotFBWeighted.convertedHallRowsDecidable
#print axioms RectangularH3.DotFBWeighted.convertedHallRowsCheck_sound
#print axioms RectangularH3.DotFBWeighted.conversionHallRowsCheck_sound
