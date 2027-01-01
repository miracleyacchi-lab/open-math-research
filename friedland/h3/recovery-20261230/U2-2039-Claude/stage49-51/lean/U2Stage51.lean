import U2Stage50
import U2Stage48
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
variable {a b c d:ℕ}

theorem diagonal51 (st:Strict a b c) (h:base a b c) (cap:deficit a b c≤3*b)
    (ha:12≤a) (hb:97≤b)
    (gap:b-a≤2*(deficit a b c-L a b)+deficit a b c/(deficit a b c-L a b)):
    GridSpan a b c (expected a b c):=by
  let d:=deficit a b c-L a b
  obtain ⟨hd,eq,sq,_,_⟩:=facts (project h)
  obtain ⟨_,_,asp,_⟩:=estimate st (project h) cap ha (by omega)
  have sm:=subthird (project h) cap ha (by omega)
  have vol:=(volume st eq).1
  have ll:L a b+2=a+b:=by unfold L;omega
  have up:deficit a b c<(deficit a b c/d+1)*d:=by
    exact (Nat.div_lt_iff_lt_mul (by omega:d>0)).mp (Nat.lt_succ_self _)
  have lo:deficit a b c/d+1≤d:=(Nat.div_lt_iff_lt_mul (by omega:d>0)).mpr sq
  obtain ⟨hj,ka,kr,tr,sz,fit,wide,rm,pr⟩:=package50 hb st.ordered₁ asp ll eq sm gap
    (Nat.div_mul_le_self _ _) up lo vol
  exact paid47 st eq (by omega) hj ka kr tr sz fit wide rm pr

def finite51 (a b c:ℕ) : Prop :=
  finite22 a b c ∧ (b≤97 ∨ (a=7 ∧ b≤204))

theorem reduce51 (st:Strict a b c) (h:base a b c) (old:finite48 a b c)
    (cap:deficit a b c≤3*b) (bad:¬GridSpan a b c (expected a b c)) : finite51 a b c := by
  refine ⟨old.1,?_⟩
  by_cases hb:97≤b
  · by_cases ha:12≤a
    · exact (bad (diagonal51 st h cap ha hb (old.1.2 ha (by omega)).1)).elim
    have v:=old.1.1.2.1 (by omega)
    have w:=old.1.1.2.2
    by_cases he:a=7
    · exact .inr ⟨he,v⟩
    have :=w he (by omega)
    omega
  omega

theorem finite_iff51 :
    secondPort1113 (onBand base finite48) ↔ secondPort1113 (onBand base finite51) := by
  constructor
  · intro h a b c st g
    have low:=g.1.2.2
    exact h st ⟨⟨g.1.1,⟨g.1.2.1,by omega⟩⟩,g.2⟩
  intro h a b c st g cap edge
  by_cases grid:GridSpan a b c (expected a b c)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _
    exact grid
  exact h st ⟨⟨g.1.1,reduce51 st g.1.1 g.1.2 cap grid⟩,g.2⟩ cap edge

theorem target51 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base central24) ∧ secondPort1113 (onBand base finite51) :=
  target48.trans (and_congr Iff.rfl finite_iff51)

#print axioms diagonal51
#print axioms reduce51
#check target51
#print axioms target51
end RectangularH3.U2Jan
