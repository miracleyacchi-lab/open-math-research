import EarlyGroupedGate0411
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

def gapFiveSplit0853 (m : ℕ) : ℕ := 2*(m+1)-5*((m-1)/3)

def gapFiveM0853 (m : ℕ) : Fin 5→ℕ := ![m+1,m-1,m+1,m+1,m+1]
def gapFiveD0853 : Fin 5→Fin 3 := ![0,0,2,2,2]
def gapFiveA0853 (m : ℕ) : Fin 5→Fin 5→ℕ :=
  ![![0,0,0,m+1,0],![m-1,0,0,0,0],![0,m+1,0,0,0],
    ![0,gapFiveSplit0853 m,m+1-gapFiveSplit0853 m,0,0],![0,0,m+1,0,0]]
def gapFiveQ0853 (m : ℕ) : Fin 3 → Fin 5 → ℕ :=
  ![![m-1,0,0,m+1,0],![0,0,0,0,0],
    ![0,m+1+gapFiveSplit0853 m,m+1-gapFiveSplit0853 m+(m+1),0,0]]
def gapFiveT0853 : Fin 5→ℕ := ![3,5,5,3,3]

private theorem rot (g : Fin 5) : finRotate 5 g=(![1,2,3,4,0] : Fin 5→Fin 5) g := by
  revert g
  decide +kernel
private theorem prev (g : Fin 5) : (finRotate 5).symm g=(![4,0,1,2,3] : Fin 5→Fin 5) g := by
  revert g
  decide +kernel

theorem gap_five_quota0853 (m : ℕ) (j : Fin 3) (g : Fin 5) :
    groupedQuota0411 gapFiveD0853 (gapFiveA0853 m) j g=gapFiveQ0853 m j g := by
  fin_cases j <;> fin_cases g <;>
    simp [groupedQuota0411,gapFiveD0853,gapFiveA0853,gapFiveQ0853,Fin.sum_univ_succ]

theorem gap_five_tail0853 {m : ℕ} (hm : 14≤m) (g : Fin 5) :
    2*m+5-(gapFiveM0853 m g+gapFiveM0853 m ((finRotate 5).symm g))=gapFiveT0853 g := by
  rw [prev]
  fin_cases g <;> simp [gapFiveM0853,gapFiveT0853] <;> omega

theorem gap_five_total0853 {m : ℕ} (hm : 14≤m) :
    (∑ i : Fin 5,gapFiveM0853 m i)=5*m+3 := by
  simp [gapFiveM0853,Fin.sum_univ_succ]
  omega

theorem gap_five_rows0853 {m : ℕ} (hm : 14≤m) (i : Fin 5) :
    (∑ g : Fin 5,gapFiveA0853 m i g)=gapFiveM0853 m i := by
  fin_cases i <;> simp [gapFiveA0853,gapFiveM0853,gapFiveSplit0853,Fin.sum_univ_succ]; omega

theorem gap_five_packets0853 {m : ℕ} (hm : 14≤m) (i g : Fin 5) :
    gapFiveA0853 m i g=0 ∨ (gapFiveD0853 i).val+1≤gapFiveA0853 m i g := by
  fin_cases i <;> fin_cases g <;> simp [gapFiveA0853,gapFiveD0853,gapFiveSplit0853] <;> omega

theorem gap_five_legal0853 {m : ℕ} (i g : Fin 5)
    (h : 0<gapFiveA0853 m i g) : i≠g ∧ finRotate 5 i≠g := by
  rw [rot]
  fin_cases i <;> fin_cases g <;> simp [gapFiveA0853] at h ⊢

theorem gap_five_room0853 {m : ℕ} (hm : 14≤m) (g : Fin 5) :
    gapFiveM0853 m g≤2*m ∧
      gapFiveM0853 m g+gapFiveM0853 m ((finRotate 5).symm g)<2*m+5 ∧
      2*m≤gapFiveM0853 m g+gapFiveM0853 m ((finRotate 5).symm g) := by
  rw [prev]
  fin_cases g <;> simp [gapFiveM0853] <;> omega

theorem gap_five_class0853 {m : ℕ} (hm : 14≤m) (i : Fin 5) :
    2*m-gapFiveM0853 m (finRotate 5 i)+(gapFiveD0853 i).val=gapFiveM0853 m i := by
  rw [rot]
  fin_cases i <;> simp [gapFiveM0853,gapFiveD0853] <;> omega

#print axioms gap_five_quota0853
#print axioms gap_five_tail0853
#print axioms gap_five_total0853
#print axioms gap_five_rows0853
#print axioms gap_five_packets0853
#print axioms gap_five_legal0853
#print axioms gap_five_room0853
#print axioms gap_five_class0853
end RectangularH3.Backwards107
