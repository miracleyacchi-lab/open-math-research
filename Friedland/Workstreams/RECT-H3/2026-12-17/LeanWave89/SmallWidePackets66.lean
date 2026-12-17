import SmallWideShift61

namespace RectangularH3.SmallWide

def packetExtra (y d : ℤ) : ℤ := if y%d=0 then 0 else 1
def packetPrimary (M y d : ℤ) : ℤ := M-y/d-packetExtra y d

/-- SIX_GATES §1 floor slots, with the one exceptional label counted
separately and actual derivative credits conserved exactly. -/
theorem exact_packet_slots (m M y d P : ℤ)
    (hd : 0<d) (hm : m≤M) (hM : M≤m+1)
    (low : d*P≤y) (high : y≤d*(m-P)) :
    P≤y/d ∧ y/d≤m+1-P ∧
    P≤packetPrimary M y d ∧ packetPrimary M y d≤m+1-P ∧
    0≤y%d ∧ y%d<d ∧
    packetPrimary M y d*d+(packetExtra y d*d-y%d)=M*d-y ∧
    (y/d)*d+y%d=y := by
  have nonneg := Int.emod_nonneg y (ne_of_gt hd)
  have rem := Int.emod_lt_of_pos y hd
  have splitY := Int.emod_add_ediv_mul y d
  have hq : P≤y/d := (Int.le_ediv_iff_mul_le hd).2 (by simpa [mul_comm] using low)
  have top : y/d<m-P+1 := (Int.ediv_lt_iff_lt_mul hd).2 (by nlinarith only [high,hd])
  have top' : y/d≤m-P := by omega
  have paid : y/d+packetExtra y d≤m-P := by
    by_cases hr : y%d=0
    · simp [packetExtra,hr,top']
    · have strict : y/d < m-P := by
        apply lt_of_le_of_ne top'
        intro he
        rw [he] at splitY
        have hrpos : 0<y%d := lt_of_le_of_ne nonneg (Ne.symm hr)
        nlinarith only [splitY,high,hrpos]
      simp only [packetExtra,if_neg hr]
      omega
  have extra : 0≤packetExtra y d := by unfold packetExtra; split <;> decide
  refine ⟨hq,by omega,?_,?_,nonneg,rem,?_,?_⟩
  · unfold packetPrimary
    linarith
  · unfold packetPrimary
    linarith
  · unfold packetPrimary
    nlinarith only [splitY]
  · linarith only [splitY]

/-- At receiver i+2, the primary from i and the secondary from its
predecessor pay the original X exactly; no rounding credit is lost. -/
theorem packet_receiver_credit (M yi yprev di dprev Xg : ℤ)
    (cycle : yi-yprev=M*di-Xg) :
    packetPrimary M yi di*di+(packetExtra yi di*di-yi%di) +
      ((yprev/dprev)*dprev+yprev%dprev)=Xg := by
  have one := Int.emod_add_ediv_mul yi di
  have two := Int.emod_add_ediv_mul yprev dprev
  unfold packetPrimary
  nlinarith only [one,two,cycle]

#print axioms exact_packet_slots
#print axioms packet_receiver_credit
end RectangularH3.SmallWide
