import EarlyGroupedGate0411
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

def gapFiveM0812 (m : ℕ) : Fin 5→ℕ := ![m+1,m-1,m+1,m+1,m+1]
def gapFiveD0812 : Fin 5→Fin 3 := ![0,0,2,2,2]
def gapFiveA0812 (m : ℕ) : Fin 5→Fin 5→ℕ :=
  ![![0,0,0,m+1,0],![m-1,0,0,0,0],![0,m+1,0,0,0],
    ![0,(m+5)/2,m+1-(m+5)/2,0,0],![0,0,m+1,0,0]]
def gapFiveQ0812 (m : ℕ) : Fin 3 → Fin 5 → ℕ :=
  ![![m-1,0,0,m+1,0],![0,0,0,0,0],
    ![0,m+1+(m+5)/2,m+1-(m+5)/2+(m+1),0,0]]
def gapFiveT0812 : Fin 5→ℕ := ![3,5,5,3,3]

private theorem rot (g : Fin 5) : finRotate 5 g=(![1,2,3,4,0] : Fin 5→Fin 5) g := by
  revert g
  decide +kernel
private theorem prev (g : Fin 5) : (finRotate 5).symm g=(![4,0,1,2,3] : Fin 5→Fin 5) g := by
  revert g
  decide +kernel

theorem gap_five_quota0812 (m : ℕ) (j : Fin 3) (g : Fin 5) :
    groupedQuota0411 gapFiveD0812 (gapFiveA0812 m) j g=gapFiveQ0812 m j g := by
  fin_cases j <;> fin_cases g <;>
    simp [groupedQuota0411,gapFiveD0812,gapFiveA0812,gapFiveQ0812,Fin.sum_univ_succ]

theorem gap_five_tail0812 {m : ℕ} (hm : 26≤m) (g : Fin 5) :
    2*m+5-(gapFiveM0812 m g+gapFiveM0812 m ((finRotate 5).symm g))=gapFiveT0812 g := by
  rw [prev]
  fin_cases g <;> simp [gapFiveM0812,gapFiveT0812] <;> omega

theorem gap_five_total0812 {m : ℕ} (hm : 26≤m) :
    (∑ i : Fin 5,gapFiveM0812 m i)=5*m+3 := by
  simp [gapFiveM0812,Fin.sum_univ_succ]
  omega

theorem gap_five_rows0812 {m : ℕ} (hm : 26≤m) (i : Fin 5) :
    (∑ g : Fin 5,gapFiveA0812 m i g)=gapFiveM0812 m i := by
  fin_cases i <;> simp [gapFiveA0812,gapFiveM0812,Fin.sum_univ_succ]; omega

theorem gap_five_packets0812 {m : ℕ} (hm : 26≤m) (i g : Fin 5) :
    gapFiveA0812 m i g=0 ∨ (gapFiveD0812 i).val+1≤gapFiveA0812 m i g := by
  fin_cases i <;> fin_cases g <;> simp [gapFiveA0812,gapFiveD0812] <;> omega

theorem gap_five_legal0812 {m : ℕ} (i g : Fin 5)
    (h : 0<gapFiveA0812 m i g) : i≠g ∧ finRotate 5 i≠g := by
  rw [rot]
  fin_cases i <;> fin_cases g <;> simp [gapFiveA0812] at h ⊢

theorem gap_five_room0812 {m : ℕ} (hm : 26≤m) (g : Fin 5) :
    gapFiveM0812 m g≤2*m ∧
      gapFiveM0812 m g+gapFiveM0812 m ((finRotate 5).symm g)<2*m+5 ∧
      2*m≤gapFiveM0812 m g+gapFiveM0812 m ((finRotate 5).symm g) := by
  rw [prev]
  fin_cases g <;> simp [gapFiveM0812] <;> omega

theorem gap_five_class0812 {m : ℕ} (hm : 26≤m) (i : Fin 5) :
    2*m-gapFiveM0812 m (finRotate 5 i)+(gapFiveD0812 i).val=gapFiveM0812 m i := by
  rw [rot]
  fin_cases i <;> simp [gapFiveM0812,gapFiveD0812] <;> omega

#print axioms gap_five_quota0812
#print axioms gap_five_tail0812
#print axioms gap_five_total0812
#print axioms gap_five_rows0812
#print axioms gap_five_packets0812
#print axioms gap_five_legal0812
#print axioms gap_five_room0812
#print axioms gap_five_class0812
end RectangularH3.Backwards107
