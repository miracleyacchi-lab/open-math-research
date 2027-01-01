import U2Stage75
import U2Table74
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000
variable {a b c b0 n d:ℕ}

theorem edge76 (st:Strict a b c) (ha:38≤a) (sum:a+b=81) (e:deficit a b c=89)
    (top:c=smallRankHigh0225 a b (expected a b c)):GridSpan a b c (expected a b c):=by
  have ab:=st.ordered₁
  have vol:=(Reduction980.volume (c:=c) st.first ab (by omega)).1
  rcases (show a=38 ∨ a=39 ∨ a=40 by omega) with rfl|rfl|rfl
  · have eq:b=43:=by omega
    subst b
    rw [show expected 38 43 c=1545 by omega,
      show smallRankHigh0225 38 43 1545=1371 by decide +kernel] at top
    subst c
    apply exact75 (j:=9) (t:=0) st <;> first | decide +kernel | (unfold Bank29.Feasible; decide +kernel)
  · have eq:b=42:=by omega
    subst b
    rw [show expected 39 42 c=1549 by omega,
      show smallRankHigh0225 39 42 1549=1374 by decide +kernel] at top
    subst c
    apply exact75 (j:=9) (t:=0) st <;> first | decide +kernel | (unfold Bank29.Feasible; decide +kernel)
  have eq:b=41:=by omega
  subst b
  rw [show expected 40 41 c=1551 by omega,
    show smallRankHigh0225 40 41 1551=1376 by decide +kernel] at top
  subst c
  apply exact75 (j:=9) (t:=0) st <;> first | decide +kernel | (unfold Bank29.Feasible; decide +kernel)

theorem read76 (ha:38≤a) (ah:a≤43) (ab:a≤b) (lb:b0≤b) (high:b<b0+n)
    (cap:a+b-2+d≤3*b) (ok:Bare55.table74 b0 n=true):
    Bare55.charge74 a b d=true:=by
  unfold Bare55.table74 at ok
  simp only [bridge56] at ok
  have q:=read54 ok (i:=b-b0) (by omega)
  rw [Nat.add_sub_of_le lb] at q
  have t:=read54 q (i:=a-38) (by omega)
  rw [Nat.add_sub_of_le ha] at t
  exact read54 t (by omega)

theorem pass76 (st:Strict a b c) (h:base a b c) (ha:38≤a) (ah:a≤43) (hb:b≤56)
    (top:c=smallRankHigh0225 a b (expected a b c)) (cap:deficit a b c≤3*b):
    GridSpan a b c (expected a b c):=by
  obtain ⟨hd,eq,sq,_,_⟩:=facts (project h)
  have ab:=st.ordered₁
  let d:=deficit a b c-L a b
  have eq':a+b-2+d=deficit a b c:=eq.symm
  have hit:Bare55.charge74 a b d=true:=by
    by_cases under:b≤44
    · exact read76 ha ah ab (by omega) (by omega) (by omega) Bare55.low74
    by_cases middle:b≤50
    · exact read76 ha ah ab (by omega) (by omega) (by omega) Bare55.mid74
    exact read76 ha ah ab (by omega) (by omega) (by omega) Bare55.high74
  simp only [Bare55.charge74,Bare55.checkD54,Bool.or_eq_true,decide_eq_true_eq] at hit
  have vol:=(volume st eq).1
  have rb:a*b-deficit a b c=expected a b c:=by omega
  rw [eq',rb] at hit
  rcases hit with (((bad|yes)|reg)|alt)|seam
  · exact (not_le.mpr sq bad).elim
  · exact pass53 st h eq hd yes
  · have hs: S a b c:=(firstFacts (project h)).1
    have tail:tail1075 U2Sector40.region1086 a b c:=hs.1.1.1.1.1
    exact (tail.2.2 (.inl (.inl (.inr (.inr (.inl reg)))))).elim
  · exact justified53 st eq hd alt
  exact edge76 st ha seam.1 (by omega) top

def finite76 (a b c:ℕ):Prop:=finite73 a b c ∧ a≤37

theorem finite_iff76:
    secondPort1113 (onBand base finite73) ↔ secondPort1113 (onBand base finite76):=by
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  intro h a b c st g cap edge
  by_cases ha:a≤37
  · exact h st ⟨⟨g.1.1,g.1.2,ha⟩,g.2⟩ cap edge
  have bounds:a≤43 ∧ b≤56:=by
    rcases g.1.2.1.1 with t|z
    · exact t.2 (by omega)
    have t:=z.2.2
    omega
  intro _ _ _ _ _ _ _ _ _ _ _ _ _
  exact pass76 st g.1.1 (by omega) bounds.1 bounds.2 g.2 cap

theorem target76 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base large71) ∧ secondPort1113 (onBand base finite76):=
  target73.trans (and_congr Iff.rfl finite_iff76)
#print axioms edge76
#print axioms pass76
#check target76
#print axioms target76
end RectangularH3.U2Jan
