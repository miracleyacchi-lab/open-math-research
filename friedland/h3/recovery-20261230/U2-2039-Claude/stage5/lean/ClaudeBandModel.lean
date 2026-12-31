import Axis1063
import Bridge1084
import All1085
import StarGrid1104
import MultiGrid1110
/-! Existential band of formats closed by the existing model suppliers
(precut1063 / owner1085 / starModel1104 / multiModel1110) together with a
closing tool (ratio1063 or flex1084).  It holds for every b, so removing it
from the scope needs no enumeration.  Here `E = deficit a b c`,
`d = E - L a b`, `r = expected a b c`. -/
open RectangularH3 RectangularH3.U2Sector40
namespace RectangularH3.ClaudeU2
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Model1084 suppliers: owner1085, starModel1104, multiModel1110. -/
def strong84 (a b c:ℕ) : Prop :=
  (∃ m:ℕ, m*(deficit a b c-L a b+(a-3))<deficit a b c ∧
      deficit a b c≤m*(deficit a b c-L a b+(a-3)+1)) ∨
  (2≤deficit a b c/(deficit a b c-L a b) ∧
     (a-2)*(deficit a b c/(deficit a b c-L a b))<deficit a b c%(deficit a b c-L a b) ∧
     ∃ R:ℕ, 0<R ∧
       R*(deficit a b c%(deficit a b c-L a b)-(deficit a b c/(deficit a b c-L a b))*(a-3))≤
         deficit a b c-L a b+(a-3) ∧
       deficit a b c-L a b≤R*(deficit a b c%(deficit a b c-L a b)-1)) ∨
  (3≤deficit a b c/(deficit a b c-L a b) ∧
     (a-2)*(deficit a b c/(deficit a b c-L a b))<deficit a b c%(deficit a b c-L a b) ∧
     deficit a b c%(deficit a b c-L a b)≤
       (deficit a b c/(deficit a b c-L a b)-2)*(deficit a b c/(deficit a b c-L a b)))

/-- precut1063 supplier (Model1063 with weight w). -/
def precut63 (a b c:ℕ) : Prop :=
  ∃ m w:ℕ, m*(deficit a b c-L a b)+w≤deficit a b c ∧
    deficit a b c≤m*(deficit a b c-L a b+(a-3)) ∧ w≤a-3

/-- The single-ratio closing condition of ratio1063. -/
def ratio63 (a b c:ℕ) : Prop :=
  b≤expected a b c ∧ c≤expected a b c ∧
  ∃ p q:ℕ, 0<q ∧ p≤b ∧ p*(deficit a b c-L a b)≤q*deficit a b c ∧
    q*expected a b c≤p*(expected a b c-c)

/-- The Farey closing condition of flex1084. -/
def flex84 (a b c:ℕ) : Prop :=
  3≤deficit a b c-L a b ∧
  ∃ k p q:ℕ, 2≤k ∧ 0<q ∧ k*q<deficit a b c-L a b ∧
    (q*deficit a b c=p*(deficit a b c-L a b)+1 ∨ p*(deficit a b c-L a b)=q*deficit a b c+1) ∧
    deficit a b c-b≤(k-1)*p ∧ k*(deficit a b c-L a b+(a-3))≤deficit a b c ∧ k≤p ∧
    k≤deficit a b c-k*p ∧ k-1≤deficit a b c-L a b-k*q

def bandModel (a b c:ℕ) : Prop :=
  L a b<deficit a b c ∧ 2≤deficit a b c-L a b ∧ deficit a b c-L a b<b-a+2 ∧
  (((precut63 a b c ∨ strong84 a b c) ∧ ratio63 a b c) ∨ (strong84 a b c ∧ flex84 a b c))

theorem model84 {a b c:ℕ} (st:Strict a b c) (lt:L a b<deficit a b c)
    (hd:2≤deficit a b c-L a b) (small:deficit a b c-L a b<b-a+2) (h:strong84 a b c) :
    Model1084 a b (expected a b c) (deficit a b c-L a b) (deficit a b c) := by
  have eq:deficit a b c=L a b+(deficit a b c-L a b):=(Nat.add_sub_of_le lt.le).symm
  rcases h with ⟨m,lo,hi⟩|⟨hm,lo,R,rp,ht,rs⟩|⟨hm,lo,cap⟩
  · exact @owner1085 a b c (deficit a b c-L a b) (deficit a b c) m st eq rfl hd small lo hi
  · exact @starModel1104 a b c (deficit a b c-L a b) R st eq hd small hm lo rp ht rs
  · exact @multiModel1110 a b c (deficit a b c-L a b) st eq hd small hm lo cap

theorem gridModel {a b c:ℕ} (st:Strict a b c) (h:bandModel a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨lt,hd,small,h⟩:=h
  have a4:4≤a:=st.1
  have eq:deficit a b c=L a b+(deficit a b c-L a b):=(Nat.add_sub_of_le lt.le).symm
  rcases h with ⟨sup,br,cr,p,q,qp,width,fit,cost⟩|⟨strong,hd3,k,p,q,hk,hq,qs,one,room,fit,kp,kP,budget⟩
  · rcases sup with ⟨m,w,lo,hi,wu⟩|strong
    · exact ratio1063 (model1063 st a4 eq rfl hd small lo hi wu) br cr qp width fit cost
    · exact ratio1063 (lower1084 (w:=0) (model84 st lt hd small strong) (by decide)) br cr qp width fit cost
  · exact flex1084 (model84 st lt hd small strong) st a4 eq rfl hd3 hk hq qs one room fit kp kP budget

#print axioms gridModel
end RectangularH3.ClaudeU2
