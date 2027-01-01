import U2Split258
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m d H:ℕ}
open Num120

def low259 (a b c:ℕ):Prop:=
  5≤a ∧ a≤8 ∧ 19226≤b ∧
    (7*(2*expected a b c/a-b+1)≤expected a b c/a ∨
      13*(2*expected a b c/a-b)+15≤b ∨ 6*(c-L a b)+33≤b)

theorem closed259:secondPort1113 (onBand (after1267 S) low259):=by
  intro a b c st h cap edge _ _ _ _ _ _ _ _ _ _ _ _ hard
  let r:=expected a b c
  let d:=2*r/a-b
  let m:=r/a
  have p:=h.1.1
  obtain ⟨lo,hi,hb,s⟩:=h.1.2
  by_cases less:d<38
  · have v:=volume st (facts p).2.1
    exact grid131 st p edge hard (short258 lo hi hb cap less v.1 v.2)
  have lt:b+d=2*r/a:=by unfold d at *;omega
  have start:38≤d:=by omega
  by_cases big:216≤d
  · have cost:7*(d+1)≤m:=by
      rcases s with u|u|u
      · exact u
      · exact wide258 lo lt rfl u
      exact wide258 lo lt rfl (sixth258 lo lt edge u)
    exact grid257 st p edge ⟨lo,hi,big,cost⟩
  have z:b+d<2*(m+1):=by
    have v:r<(m+1)*a:=(Nat.div_lt_iff_lt_mul (by omega : 0<a)).mp
      (show r/a<m+1 from Nat.lt_succ_self m)
    rw [lt]
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<a)).mpr
    rw [Nat.mul_assoc];omega
  exact grid252 st p edge ⟨lo,hi,start,show 24*(d+1)≤m by omega⟩

def omit259 (B:ℕ→ℕ→ℕ→Prop) (a b c:ℕ):Prop:=B a b c ∧ ¬low259 a b c

theorem delete259 (B:ℕ→ℕ→ℕ→Prop):
    secondPort1113 (onBand base B) ↔ secondPort1113 (onBand base (omit259 B)):=by
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  intro h a b c st g
  by_cases ok:low259 a b c
  · exact closed259 st ⟨⟨project g.1.1,ok⟩,g.2⟩
  exact h st ⟨⟨g.1.1,g.1.2,ok⟩,g.2⟩

theorem full259 (k:ℕ) (up:Above k):
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base (omit259 (omit257 (omit252 (omit169 rest142))))) ∧ secondPort1113 (onBand base (cut160 k)):=
  (full257 k up).trans (and_congr (delete259 _) Iff.rfl)




#print axioms closed259
#print axioms full259
end
end RectangularH3.U2Jan
