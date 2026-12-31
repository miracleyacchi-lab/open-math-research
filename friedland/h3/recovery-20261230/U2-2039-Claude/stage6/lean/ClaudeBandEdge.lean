import ClaudeEdge
import ClaudeBandModel
/-! The model band extended to the boundary diagonal: `d + a ≤ b + 2`
instead of `d < b-a+2`.  Uses the suppliers of ClaudeEdge. -/
open RectangularH3 RectangularH3.U2Sector40
namespace RectangularH3.ClaudeU2
set_option Elab.async false
set_option maxHeartbeats 4000000

def bandEdge (a b c:ℕ) : Prop :=
  L a b<deficit a b c ∧ 2≤deficit a b c-L a b ∧ deficit a b c-L a b+a≤b+2 ∧
  (((precut63 a b c ∨ strong84 a b c) ∧ ratio63 a b c) ∨ (strong84 a b c ∧ flex84 a b c))

theorem model84e {a b c:ℕ} (st:Strict a b c) (lt:L a b<deficit a b c)
    (hd:2≤deficit a b c-L a b) (small:deficit a b c-L a b+a≤b+2) (h:strong84 a b c) :
    Model1084 a b (expected a b c) (deficit a b c-L a b) (deficit a b c) := by
  have eq:deficit a b c=L a b+(deficit a b c-L a b):=(Nat.add_sub_of_le lt.le).symm
  rcases h with ⟨m,lo,hi⟩|⟨hm,lo,R,rp,ht,rs⟩|⟨hm,lo,cap⟩
  · exact @owner1085e a b c (deficit a b c-L a b) (deficit a b c) m st eq rfl hd small lo hi
  · exact @starModel1104e a b c (deficit a b c-L a b) R st eq hd small hm lo rp ht rs
  · exact @multiModel1110e a b c (deficit a b c-L a b) st eq hd small hm lo cap

theorem gridEdge {a b c:ℕ} (st:Strict a b c) (h:bandEdge a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨lt,hd,small,h⟩:=h
  have a4:4≤a:=st.1
  have eq:deficit a b c=L a b+(deficit a b c-L a b):=(Nat.add_sub_of_le lt.le).symm
  rcases h with ⟨sup,br,cr,p,q,qp,width,fit,cost⟩|⟨strong,hd3,k,p,q,hk,hq,qs,one,room,fit,kp,kP,budget⟩
  · rcases sup with ⟨m,w,lo,hi,wu⟩|strong
    · exact ratio1063 (model1063e st a4 eq rfl hd small lo hi wu) br cr qp width fit cost
    · exact ratio1063 (lower1084 (w:=0) (model84e st lt hd small strong) (by decide)) br cr qp width fit cost
  · exact flex1084 (model84e st lt hd small strong) st a4 eq rfl hd3 hk hq qs one room fit kp kP budget

#print axioms gridEdge
end RectangularH3.ClaudeU2
