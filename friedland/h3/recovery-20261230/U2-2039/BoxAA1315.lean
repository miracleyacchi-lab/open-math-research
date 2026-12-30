import BoxAA1306
import RangesAA1314
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.Reduction980
set_option Elab.async false
set_option maxHeartbeats 6500000

def more1315 (a b c:ℕ) : Prop :=
  new1314 a b (deficit a b c) (deficit a b c-L a b)
def ready1315 : Prop := ∀ {a b c:ℕ}, Strict a b c → more1315 a b c →
  GridSpan a b c (expected a b c)
def after1315 (S:Scope) : Scope:=rest1160 more1315 (after1293 S)
def finite1315 : Prop :=
  Box193 (box1160 more1315 (box1160 mid1293 (box1160 activeHigherAA fa1275))) ∧
  Box193 (box1160 more1315 (box1160 mid1293 (box1160 activeHigherAA fb1275)))

theorem two1315 (p:ready1315) : finite1293 ↔ finite1315:=
  and_congr (trim1160 _ _ (fun st _=>p st)) (trim1160 _ _ (fun st _=>p st))

theorem move1315 (p:ready1315) (S:Scope):
    secondPort1113 (after1293 S) ↔ secondPort1113 (after1315 S):=
  port1160 _ _ (fun st _=>p st)

theorem second1315 (p:ready1315) (U:Prop) (S:Scope)
    (link:U ↔ secondPort1113 (after1293 S)):U ↔ secondPort1113 (after1315 S):=
  link.trans (move1315 p S)

theorem both1315 (p:ready1315) (U:Prop) (S:Scope)
    (link:U ↔ secondPort1113 (after1293 S) ∧ finite1293):
    U ↔ secondPort1113 (after1315 S) ∧ finite1315:=
  link.trans (and_congr (move1315 p S) (two1315 p))

/-- The hypotheses of this implication are present in tail1075 and after1315. -/
theorem outside1315 {a b c d:ℕ} {S:Scope} (old:after1315 S a b c)
    (eq:deficit a b c=L a b+d) (sq:deficit a b c<d*d):
    (a=5 → 94≤b → 2*b<3*d+30) ∧
    (a=6 → 71≤b → b+2<d ∧ (501≤b → 21*(b+4)<20*d)) ∧
    (a=7 → 96≤b → b+3<d ∧ (501≤b → 4*(b+5)≤3*d)):=by
  have h:=old.2
  unfold more1315 at h
  rw [show deficit a b c-L a b=d by omega] at h
  unfold new1314 at h
  omega
#print axioms outside1315
#print axioms two1315
#print axioms second1315
#print axioms both1315
end RectangularH3.Reduction980

namespace RectangularH3.Reduction980
set_option Elab.async false
set_option maxHeartbeats 4500000
theorem sevenLeft1315 {b c d:ℕ} {S:Scope} (old:after1315 S 7 b c)
    (eq:deficit 7 b c=L 7 b+d) (sq:deficit 7 b c<d*d) (hb:501≤b):
    129*b<50*deficit 7 b c ∧ 7*c<12*L 7 b ∧
    (expected 7 b c-deficit 7 b c)*(4*L 7 b-deficit 7 b c)<deficit 7 b c*L 7 b:=by
  have up:=((outside1315 old eq sq).2.2 rfl (by omega)).2 hb
  have line:L 7 b=b+5:=by unfold L;omega
  have fail:¬usableStrongZ 7 b c:=old.1.1.1.1.1.1.2
  have no:¬end7Z (L 7 b) (deficit 7 b c) (expected 7 b c) b c:=by
    intro x
    apply fail
    exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,Or.inl ⟨by omega,Or.inl ⟨by omega,x⟩⟩⟩)))
  unfold end7Z at no
  omega
#print axioms sevenLeft1315
end RectangularH3.Reduction980
