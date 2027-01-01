import U2Stage30
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
variable {a b c e d : ℕ}

/-- The low and high exclusions are already fields of the actual 2039 scope. -/
theorem exclude31 (s:S a b c) :
    ¬U2Sector40.region1062 a b c ∧ ¬U2Sector40.wider1074 a b c ∧
    ¬U2Sector40.borderCovered49 a b c ∧ ¬U2Sector40.edge a b c := by
  have w : tail1075 U2Sector40.region1086 a b c := s.1.1.1.1.1
  have t : base1030 a b c := w.1.1.1
  have u : thin (Charge101.unmet Unified93.second) a b c := t.1.1.1.1.1
  have y : Checked49.two a b c := u.1.1.1.1.1.1.1
  have z : Checked47.left2 a b c := y.1.1.1.1
  have old : Checked42.second a b c := z.1.1
  exact ⟨fun p => w.2.2 (.inl (.inl p)), fun p => w.2.2 (.inl (.inr (.inl p))),
     y.1.2, old.1.1.2⟩

theorem slots31 (ab:a≤b) (h:P a b c) (hb:501≤b) (big:2*b<3*a)
    (eq:deficit a b c=L a b+d) (sm:15*d<L a b) (hd:5≤d)
    (sq:deficit a b c<d*d) (lo:d*(d-1)≤deficit a b c) :
    deficit a b c+1=d*d := by
  obtain ⟨high,_,border,edge⟩:=exclude31 (firstFacts h).1
  let E:=deficit a b c
  let s:=E%d
  let m:=E/d
  change E=L a b+d at eq
  have hl:L a b+2=a+b:=by unfold L;omega
  have dc:deficit a b c-L a b=d:=by omega
  by_contra endpt
  have low:E<2*b:=by
    by_contra! hi
    apply high
    unfold U2Sector40.region1062
    dsimp only
    rw [dc]
    exact .inr (.inr (.inl ⟨hd,hi,lo,endpt⟩))
  have md : m=d-1:=Nat.div_eq_of_lt_le (by rwa [Nat.mul_comm]) (by rw [Nat.sub_add_cancel (by omega)];exact sq)
  have size:d*m+s=E:=Nat.div_add_mod E d
  have raw:d*m+d=d*d:=by rw [md,Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel (by nlinarith)]
  have sd:s<d:=Nat.mod_lt E (by omega)
  have sl:2≤s:=by
    by_contra! few
    apply edge
    unfold U2Sector40.edge
    dsimp only
    rw [dc]
    change _ ∧ _ ∧ _ ∧ _ ∧ (s=0 ∨ s≤a-3 ∧ (s=1 ∨ _))
    exact ⟨by omega,by omega,by omega,by omega,
      by by_cases h0:s=0;exact .inl h0;exact .inr ⟨by omega,.inl (by omega)⟩⟩
  apply border
  unfold U2Sector40.borderCovered49
  dsimp only
  rw [dc]
  change 5≤a ∧ 2≤d-s ∧ d<b-a+2 ∧ s<m ∧ ∃ k z:ℕ,
    s=k*(d-s)+(z+1) ∧ k+(d-s+z)≤m ∧ z+1≤a-3 ∧ (k+2)*m+k+1≤b
  exact ⟨by omega,by omega,by omega,by omega,0,s-1,by omega,by omega,by omega,by omega⟩

/-- When the remainder is two short of d and E is below 2b, d must be odd.
    This is the gcd alternative of the actual exclusion in wider1074. -/
theorem odd31 (h:P a b c) (ha:5≤a) (eq:deficit a b c=L a b+d)
    (hd:5≤d) (pos:deficit a b c+d+2=d*d) (low:deficit a b c<2*b) : d%2=1 := by
  let E:=deficit a b c
  have dc:deficit a b c-L a b=d:=by omega
  have hl:L a b+2=a+b:=by unfold L;omega
  have dm:(d-2)*d≤E:=by
    rw [Nat.sub_mul]
    omega
  have md : d-2≤E/d:=(Nat.le_div_iff_mul_le (by omega)).mpr dm
  have sv : E%d≤(a-3)*(E/d):=by
    have :=Nat.mul_le_mul_right (E/d) (show 2≤a-3 by omega)
    have :=Nat.mod_lt E (show 0<d by omega)
    omega
  by_contra bad
  have even : 2∣d:=by exact Nat.dvd_of_mod_eq_zero (by omega)
  have total:2∣E+d:=by
    have dv:=dvd_mul_of_dvd_left even d
    rw [←pos] at dv
    exact (Nat.dvd_add_iff_left (show 2∣2 by decide)).mpr dv
  have g:=Nat.dvd_gcd even ((Nat.dvd_add_iff_left even).mpr total)
  have gg:=Nat.le_of_dvd (Nat.gcd_pos_of_pos_left E (by omega:0<d)) g
  apply (exclude31 (firstFacts h).1).2.1
  unfold U2Sector40.wider1074
  dsimp only
  rw [dc]
  exact ⟨by omega,by omega,sv,.inl (show Nat.gcd d E ≠ 1 from ne_of_gt gg)⟩

def three31 (b e d:ℕ) : Prop :=
  e+1=d*d ∨ e+d+1=d*d ∨ (e+d+2=d*d ∧ (e<2*b → d%2=1))

theorem select31 (ab:a≤b) (h:P a b c) (hb:501≤b) (big:2*b<3*a)
    (eq:deficit a b c=L a b+d) (sm:15*d<L a b) (hd:5≤d)
    (sq:deficit a b c<d*d) (six:six30 (deficit a b c) d) :
    three31 b (deficit a b c) d := by
  by_cases lo:d*(d-1)≤deficit a b c
  · exact .inl (slots31 ab h hb big eq sm hd sq lo)
  rw [Nat.mul_sub,Nat.mul_one] at lo
  unfold six30 at six
  by_cases n:deficit a b c+d+1=d*d
  · exact .inr (.inl n)
  have pos : deficit a b c+d+2=d*d:=by omega
  exact .inr (.inr ⟨pos,odd31 h (by omega) eq hd pos⟩)

def finite31 (a b c:ℕ) : Prop :=
  let e:=deficit a b c
  let d:=e-L a b
  finite30 a b c ∧ (501≤b → three31 b e d)

theorem reduce31 (st:Strict a b c) (h:base a b c)
    (old:finite30 a b c) : finite31 a b c := by
  refine ⟨old,?_⟩
  intro hb
  have ha:12≤a:=(old.2 hb).1
  have diag:newDiagonal a b c:=by
    rcases old.1.1.1.1.2 with s|u|v
    · unfold short at s;omega
    · have :=u.1;omega
    exact v
  have main:=diag.1.2.2.2.2.2.2.2
  rcases main with low|⟨_,_,big,sm,_⟩
  · omega
  obtain ⟨_,eq,sq,_,_⟩:=facts (project h)
  obtain ⟨_,hd,_,_,_,_,six⟩:=old.2 hb
  exact select31 st.ordered₁ (project h) hb big eq sm (by omega) sq six

theorem finite_iff31 :
    secondPort1113 (onBand base finite30) ↔ secondPort1113 (onBand base finite31) := by
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  intro h a b c st g
  exact h st ⟨⟨g.1.1,reduce31 st g.1.1 g.1.2⟩,g.2⟩

theorem target31 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base central24) ∧ secondPort1113 (onBand base finite31) :=
  target30.trans (and_congr Iff.rfl finite_iff31)
#print axioms exclude31
#print axioms slots31
#print axioms odd31
#print axioms select31
#print axioms reduce31
#print axioms finite_iff31
#check target31
#print axioms target31
end RectangularH3.U2Jan
