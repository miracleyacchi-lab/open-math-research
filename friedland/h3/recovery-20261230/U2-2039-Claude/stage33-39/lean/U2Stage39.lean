import U2Stage38
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
variable {a b c d:ℕ}

theorem first39 (st:Strict a b c) (hb:501≤b) (big:2*b<3*a)
    (eq:deficit a b c=L a b+d) (hd:30≤d) (sm:15*d<L a b)
    (u:deficit a b c+1=d*d) : GridSpan a b c (expected a b c) := by
  by_contra bad
  have e:deficit a b c+1=(d-1+1)*d:=by rw [Nat.sub_add_cancel (by omega)];exact u
  have h:=end38 st hb big eq hd sm (by omega) (by omega) (.inl e) bad
  have :=h.1
  omega

theorem third39 (st:Strict a b c) (hb:501≤b) (big:2*b<3*a)
    (eq:deficit a b c=L a b+d) (hd:30≤d) (sm:15*d<L a b)
    (u:deficit a b c+d+2=d*d) : GridSpan a b c (expected a b c) := by
  by_contra bad
  have e:deficit a b c+2=(d-2+1)*d:=by rw [Nat.add_mul,Nat.sub_mul,Nat.one_mul];omega
  have h:=end38 st hb big eq hd sm (by omega) (by omega) (.inr e) bad
  have :=h.2.1
  omega

theorem except39 (st:Strict a b c) (hb:501≤b) (big:2*b<3*a)
    (eq:deficit a b c=L a b+d) (hd:30≤d) (sm:15*d<L a b)
    (bad:¬GridSpan a b c (expected a b c)) (hit:three31 b (deficit a b c) d) :
    deficit a b c+d+1=d*d ∧ 1+expected a b c*((d-2)*(d-1)-1)≤c*(L a b+1) := by
  rcases hit with u|u|⟨u,_⟩
  · exact (bad (first39 st hb big eq hd sm u)).elim
  · have e:deficit a b c+1=(d-2+1)*d:=by rw [Nat.add_mul,Nat.sub_mul,Nat.one_mul];omega
    obtain ⟨_,_,w,p,pl,gw,small,low⟩:=end38 st hb big eq hd sm (by omega) (by omega) (.inl e) bad
    rw [gw] at small
    rw [show (d-2)*(d-1)-1=w by omega,←pl]
    exact ⟨u,low⟩
  exact (bad (third39 st hb big eq hd sm u)).elim

def finite39 (a b c:ℕ) : Prop :=
  let e:=deficit a b c
  let d:=e-L a b
  finite31 a b c ∧ (501≤b → e+d+1=d*d ∧ 1+expected a b c*((d-2)*(d-1)-1)≤c*(L a b+1))

theorem reduce39 (st:Strict a b c) (h:base a b c) (old:finite31 a b c)
    (bad:¬GridSpan a b c (expected a b c)) : finite39 a b c := by
  refine ⟨old,?_⟩
  intro hb
  have ha:12≤a:=(old.1.2 hb).1
  have diag:newDiagonal a b c:=by
    rcases old.1.1.1.1.1.2 with s|u|v
    · unfold short at s;omega
    · have :=u.1;omega
    exact v
  have main:=diag.1.2.2.2.2.2.2.2
  rcases main with low|⟨_,_,big,sm,_⟩
  · omega
  obtain ⟨_,eq,_,_,_⟩:=facts (project h)
  exact except39 st hb big eq (old.1.2 hb).2.1 sm bad (old.2 hb)

theorem finite_iff39 :
    secondPort1113 (onBand base finite31) ↔ secondPort1113 (onBand base finite39) := by
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  intro h a b c st g cap edge
  by_cases grid:GridSpan a b c (expected a b c)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _
    exact grid
  exact h st ⟨⟨g.1.1,reduce39 st g.1.1 g.1.2 grid⟩,g.2⟩ cap edge

theorem target39 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base central24) ∧ secondPort1113 (onBand base finite39) :=
  target31.trans (and_congr Iff.rfl finite_iff39)

theorem formerlyBlocked39a : GridSpan 595 596 343290 353396 :=
  first39 (d:=35) ⟨by decide,by decide,by decide,by decide⟩ (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)
theorem formerlyBlocked39c : GridSpan 560 595 322230 332012 :=
  third39 (d:=35) ⟨by decide,by decide,by decide,by decide⟩ (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

#print axioms first39
#print axioms third39
#print axioms except39
#print axioms reduce39
#print axioms finite_iff39
#check target39
#print axioms target39
#print axioms formerlyBlocked39a
#print axioms formerlyBlocked39c
end RectangularH3.U2Jan
