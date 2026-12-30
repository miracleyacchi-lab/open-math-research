import FBAutoHallRows

/- SOURCE ONLY UNTESTED. Exact distinguished-height freedom, consuming
accepted balanced counts and exact old finite Hall gate (not new scaled/shifted).
Any true check proves literal original HallRows; false inconclusive. -/
namespace RectangularH3.DotFBWeighted
open Finset
open scoped BigOperators

def headQ (n E j d:ℕ):Fin (n+1)→ℕ :=
  balancedRest n (E+j+1-d) d

def headV (a n E j d:ℕ):Fin (n+1)→ℕ :=
  scoreV a d j 0 (headQ n E j d) (autoP n j)

def headU (a n E j d:ℕ):Fin (n+1)→ℕ :=
  scoreU a d j 0 (headQ n E j d) (autoP n j)

def headHallRowsTest (a n E j d:ℕ):Prop :=
  let T:=E+j+1
  let q:=headQ n E j d
  let p:=autoP n j
  let u:=headU a n E j d
  let v:=headV a n E j d
  0<n ∧ 1≤d ∧ n+d≤T ∧ T≤(n+1)*d ∧ j≤n ∧ 1≤a-(j+1) ∧
  (∀i:Fin (n+1),u i+v i≤a-(j+1)) ∧
  (∀i:Fin (n+1),i≠0→p i+v i≤q i ∧ p i≤j ∧ p i+u i+v i+d≤a ∧
    p i+u i+v i+1+(j+1+v i-q i)*(d-1)≤a) ∧
  finiteBalancedHallTest (a-(j+1)) d j u v

theorem headHallRowsTest_sound (a n E j d:ℕ) (hit:headHallRowsTest a n E j d) :
    HallRows a j E (0:Fin (n+1)) (headQ n E j d) (autoP n j)
      (headU a n E j d) (headV a n E j d) := by
  obtain ⟨hn,hd,hroom,hpay,hj,hm,fit,rows,hall⟩:=hit
  have hS:n≤E+j+1-d:=by omega
  have hCap:E+j+1-d≤n*d:=by
    rw [Nat.succ_mul] at hpay
    omega
  have hq0:headQ n E j d 0=d:=by simp [headQ]
  have hqsum:(∑i,headQ n E j d i)=E+j+1:=by
    unfold headQ
    rw [balancedRest_sum n (E+j+1-d) d hn]
    omega
  have hpos:∀i,0<headQ n E j d i:=fun i=>balancedRest_pos n (E+j+1-d) d hn hS hd i
  have htop:∀i,headQ n E j d i≤d:=fun i=>balancedRest_le n (E+j+1-d) d d hn hCap le_rfl i
  obtain ⟨p0,pt,_⟩:=balancedPaymentRows_spec n j hn hj
  unfold HallRows
  dsimp only
  rw [hq0]
  exact ⟨hm,hd,hpos,htop,p0,by simp [headU,scoreU],by simp [headV,scoreV],
    hqsum,pt.symm.le,fit,rows,(finiteBalancedHallTest_iff _ _ _ _ _).mp hall⟩

def headHallRowsDecidable (a n E j d:ℕ):Decidable (headHallRowsTest a n E j d) := by
  unfold headHallRowsTest finiteBalancedHallTest
  infer_instance

def headHallRowsCheck (a n E j d:ℕ):Bool :=
  @decide (headHallRowsTest a n E j d) (headHallRowsDecidable a n E j d)

theorem headHallRowsCheck_sound (a n E j d:ℕ) (hit:headHallRowsCheck a n E j d=true) :
    HallRows a j E (0:Fin (n+1)) (headQ n E j d) (autoP n j)
      (headU a n E j d) (headV a n E j d) := by
  apply headHallRowsTest_sound
  unfold headHallRowsCheck at hit
  exact @of_decide_eq_true (headHallRowsTest a n E j d) (headHallRowsDecidable a n E j d) hit

/-- Optional signed weighted necessary budget screen, proved mathematically in
the companion note. Soundness of positive search below does NOT require this
filter's completeness or any false-check inference. -/
def headWeightRoom (a n E j d:ℕ):Bool :=
  let m:=a-(j+1)
  decide (0≤(n:Int)*((a:Int)-1)-(j:Int)*(j:Int)+
    ((d:Int)-1)*((E:Int)+(j:Int)+1-(d:Int)-(n:Int)*((j:Int)+1))-
    (d:Int)*(j:Int)*(m:Int))

/-- Bounded original head search only, d<=a. This signature is a drop-in
alternative positive check for the original exact scanV+window bridge. -/
def anyHeadHallRowsCheck (a n E j:ℕ):Bool :=
  (List.range (a+1)).any fun d => headWeightRoom a n E j d && headHallRowsCheck a n E j d

theorem anyHeadHallRowsCheck_sound (a n E j:ℕ) (hit:anyHeadHallRowsCheck a n E j=true) :
    ∃d:ℕ, HallRows a j E (0:Fin (n+1)) (headQ n E j d) (autoP n j)
      (headU a n E j d) (headV a n E j d) := by
  unfold anyHeadHallRowsCheck at hit
  obtain ⟨d,_,h⟩:=List.any_eq_true.mp hit
  exact ⟨d,headHallRowsCheck_sound _ _ _ _ _ ((Bool.and_eq_true _ _).mp h).2⟩

end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.headHallRowsTest_sound
#print axioms RectangularH3.DotFBWeighted.headHallRowsDecidable
#print axioms RectangularH3.DotFBWeighted.headHallRowsCheck_sound
#print axioms RectangularH3.DotFBWeighted.anyHeadHallRowsCheck_sound
