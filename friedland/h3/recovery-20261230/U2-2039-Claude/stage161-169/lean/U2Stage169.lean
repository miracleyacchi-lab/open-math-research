import U2StageA36
import U2Flex168
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 72000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}
open Num120

def flex169 (a b c:Nat):Prop:=
  ∃m d H:ℕ,Flex a b c (expected a b c) m d H ∧
     c*deficit a b c+a*d≤expected a b c*L a b

theorem grid169 (h:flex169 a b c):GridSpan a b c (expected a b c):=by
  obtain ⟨m,d,H,u,v⟩:=h
  have start:=u.start
  have rate:=u.rates.2.2.2.1
  rw [show a*(2*b)=2*(a*b) by rw [Nat.mul_left_comm]] at rate
  have e:expected a b c+deficit a b c=a*b:=by unfold deficit;omega
  obtain ⟨w,ok⟩:=u.paper v e (by unfold L;omega)
  exact verify123 ok

theorem easy169 {m d H:ℕ} (ha:5≤a) (cap:a≤8) (hd:37≤d) (hs:3*H≤m)
    (gap:d+6≤H) (lt:b+d=2*expected a b c/a) (rt:c=b+d+H) (ct:m=expected a b c/a)
    (vol:c*deficit a b c+a*d≤expected a b c*L a b):GridSpan a b c (expected a b c):=
  grid169 ⟨m,d,H,Flex.make ha cap hd hs gap lt rt ct,vol⟩

theorem closed169:secondPort1113 (onBand (after1267 S) flex169):=by
  intro a b c _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact grid169 h.1.2

def omit169 (B:ℕ→ℕ→ℕ→Prop) (a b c:ℕ):Prop:=B a b c ∧ ¬flex169 a b c

theorem delete169 (B:ℕ→ℕ→ℕ→Prop):
    secondPort1113 (onBand base B) ↔ secondPort1113 (onBand base (omit169 B)):=by
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  intro h a b c st g
  by_cases ok:flex169 a b c
  · exact closed169 st ⟨⟨project g.1.1,ok⟩,g.2⟩
  exact h st ⟨⟨g.1.1,g.1.2,ok⟩,g.2⟩

theorem full169 (m:ℕ) (up:Above m):
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base (omit169 rest142)) ∧ secondPort1113 (onBand base (cut160 m)):=
  (from160 m up).trans (and_congr (delete169 rest142) Iff.rfl)

#check easy169
#print axioms easy169
#print axioms closed169
#check full169
#print axioms full169
end
end RectangularH3.U2Jan
