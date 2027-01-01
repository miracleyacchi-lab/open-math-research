import U2Stage21
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

variable {a b c d E r l m : ℕ}

theorem ceilBound22 {x y q : ℕ} (hx : 0<x) (hy : 0<y) (budget : x≤q*y) :
    x ⌈/⌉ y ≤ q := by
  have t := (ThirdV.ceilBounds hx hy).2.1
  by_contra! z
  have := Nat.mul_le_mul_right y (show q≤x ⌈/⌉ y-1 by omega)
  omega

/-- A global width estimate, including b below 501. Both ceilings in
    (36) are at most m+3. Thus a surviving format has b-a ≤ 2d+m. -/
theorem width22 (ab : a≤b) (large : 70≤b) (aspect : 5*b≤16*a)
    (hl : l+2=a+b) (he : E=l+d) (vol : r+E=a*b) (sq : E<d*d)
    (small : 3*d<l) (hm : m=E/d) (nr : ¬ ThirdV.Corr715 a b E r d l) :
    b-a ≤ 2*d+m ∧ b-a < 3*d := by
  have ha : 22≤a := by omega
  have hd : 10≤d := by
    by_contra! z
    have t : d*d≤9*9 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have cost := Nat.mul_le_mul_right b ha
  have ep : 0<E := by omega
  have rp : 0<r-E := by omega
  have dp : 0<d := by omega
  have lp : 0<l := by omega
  have ml : m*d≤E := by rw [hm]; exact Nat.div_mul_le_self _ _
  have mu : E<(m+1)*d := (Nat.div_lt_iff_lt_mul dp).mp (by omega)
  have md : m<d := by rw [hm]; exact (Nat.div_lt_iff_lt_mul dp).mpr sq
  have mm : m*m≤E := (Nat.mul_le_mul_left m md.le).trans ml
  have room : m+3≤a-2 := by
    by_contra! z
    have t := Nat.mul_le_mul_right m (show 18≤m by omega)
    omega
  have rr : E*E≤2*d*(r-E) := by
    have b1 := Nat.mul_le_mul (show 5*E≤28*a by omega) (show 3*E≤8*b by omega)
    have b2 := Nat.mul_le_mul_right (r-E) hd
    have b3 : 3*(a*b)≤4*(r-E) := by omega
    nlinarith only [b1,b2,b3,Nat.zero_le (a*b)]
  have k1 : (E*E) ⌈/⌉ (d*l) ≤ m+3 := by
    apply ceilBound22 (Nat.mul_pos ep ep) (Nat.mul_pos dp lp)
    have z := Nat.mul_le_mul_right l mu.le
    have y := Nat.mul_le_mul_right d (show E≤2*l by omega)
    nlinarith only [z,y,congrArg (fun t => E*t) he]
  have k2 : (E*r) ⌈/⌉ (d*(r-E)) ≤ m+3 := by
    apply ceilBound22 (Nat.mul_pos ep (by omega)) (Nat.mul_pos dp rp)
    have z := Nat.mul_le_mul_right (r-E) mu.le
    nlinarith only [z,rr,congrArg (fun t => E*t) (Nat.sub_add_cancel (show E≤r by omega))]
  let k := ThirdV.K715 E r d l
  have kb : k ≤ m+3 := by unfold k ThirdV.K715; omega
  have one : k ⌈/⌉ (a-2) ≤ 1 := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    have t : (k+(a-2)-1)/(a-2) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (show 0<a-2 by omega)]
      omega
    omega
  have W : b-a ≤ 2*d+m := by
    by_contra! wide
    apply nr
    change d≤l ∧ 2*E≤r ∧ (k ⌈/⌉ (a-2))*(d+(a-2))≤b-k ∧
      (d+(a-2))+(k ⌈/⌉ (a-2))*d≤b-k
    have v := Nat.mul_le_mul_right (d+(a-2)) one
    have z := Nat.mul_le_mul_right d one
    omega
  exact ⟨W,by omega⟩

def finite22 (a b c : ℕ) : Prop :=
  let E := deficit a b c
  let d := E-L a b
  finite21 a b c ∧
    (12≤a → 70≤b → b-a ≤ 2*d+E/d ∧ b-a < 3*d ∧ b-a ≤ 257)

theorem reduceFinite (st : Strict a b c) (h : base a b c) (cut : finite21 a b c) :
    finite22 a b c := by
  refine ⟨cut,?_⟩
  intro ha hb
  have hp := project h
  have diag : newDiagonal a b c := by
    rcases cut.1.1.2 with s|u|v
    · unfold short at s; omega
    · have := u.1; omega
    exact v
  have hl : L a b + 2 = a+b := by unfold L; omega
  obtain ⟨dp,eq,sq,_,_⟩ := facts hp
  have notready := (firstFacts hp).2.2.2.1
  have nr : ¬ThirdV.Corr715 a b (deficit a b c) (expected a b c)
      (deficit a b c-L a b) (L a b) := fun x => notready ⟨by omega,x⟩
  obtain ⟨_,_,aspect,_,_,small,_⟩ := diag.1
  obtain ⟨w,n⟩ := width22 st.ordered₁ hb aspect hl eq (volume st eq).1 sq small rfl nr
  have hi := diag.2.1
  exact ⟨w,n,by omega⟩

theorem u2_iff22 :
    secondPort1113 (after1267 S) ↔
      secondPort1113 (onBand base central21) ∧ secondPort1113 (onBand base finite22) := by
  refine u2_iff21.trans (and_congr Iff.rfl ?_)
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  intro h a b c st g
  exact h st ⟨⟨g.1.1,reduceFinite st g.1.1 g.1.2⟩,g.2⟩

#print axioms width22
#print axioms reduceFinite
#print axioms u2_iff22
end RectangularH3.U2Jan
