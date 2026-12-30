import FinitePortNarrow2039

/-! Source-only precise old nonhit eliminators. Uses only previously checked
raw declarations in SelectedActualFiniteCore2039 and exact old finite scope;
no Flow38, Plan geometry, Table316 proof import, or replacement predicates. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.DotFiniteNarrow2039
open Reduction980

/-- The old FA ancestry already rejects Checked42.sharedPay. Source:
    FAOldFlowGuard2039.lean 15–21, exact projection unchanged. -/
theorem fa_pre_no_shared2039 {a b r : ℕ}
    (h : box1160 done1161 pendingFA a b r) :
    ¬ Checked42.sharedPay a b (smallRankHigh0225 a b r) := by
  have base : beyond Unified109.finiteA a b r := h.1.1
  have p : Checked60.A a b r := base.1.1.1.1.1.1.1.1.1.1.1
  have q : Checked52.A a b r := p.1.1.1.1
  have z : Checked47.A a b r := q.1.1.1.1.1.1.1.1
  exact z.1.2

/-- Certify actual TwoLite40.accept directly instead of importing/reproving
    Two38 geometry. It is an actual old rejection, not an extra paid cut. -/
theorem fa_pre_no_twoLite2039 {a b r : ℕ}
    (h : box1160 done1161 pendingFA a b r) :
    ¬ TwoLite40.accept a b (smallRankHigh0225 a b r-L a b) := by
  intro paid
  exact fa_pre_no_shared2039 h (.inl (.inr (.inr (.inl paid))))

/-- The exact done1161 ancestry already rejects every positive original
    AppendixR checkPlan witness, including ones not in an existing table. -/
theorem pre_no_checkPlan2039 {S : Scope} {a b r e j t : ℕ}
    {z : RectangularH3.AppendixV.Table.Codes}
    (h : box1160 done1161 S a b r) :
    ¬ (RectangularH3.AppendixR.Plans.checkPlan
      ((a,b,smallRankHigh0225 a b r,expected a b (smallRankHigh0225 a b r),e),j,t,z)=true) := by
  intro hit
  exact h.2 (.inr (.inl ⟨e,j,t,z,hit⟩))

/-- Earlier WideV24.acceptsV is also an original nonhit. -/
theorem pre_no_acceptsV2039 {S : Scope} {a b r j t : ℕ}
    (h : box1160 done1161 S a b r) :
    ¬ (RectangularH3.Upper.Ridge.WideV24.acceptsV a b
      (smallRankHigh0225 a b r) j t=true) := by
  intro hit
  exact h.2 (.inl (.inr (.inl ⟨j,t,hit⟩)))

/-- All original V.4 table rows except last3 are forbidden, with the original
    expected at cHigh. The three last3 are not asserted true residuals. -/
theorem pre_no_earlier_vrow2039 {S : Scope} {a b r e hgt : ℕ}
    (h : box1160 done1161 S a b r)
    (row : (a,b,e,smallRankHigh0225 a b r,expected a b (smallRankHigh0225 a b r),hgt)
      ∈ RectangularH3.AppendixV.Table.rows)
    (ordinary : (a,b,e,smallRankHigh0225 a b r,expected a b (smallRankHigh0225 a b r),hgt)
      ∉ RectangularH3.AppendixV.Table.last3) : False := by
  exact h.2 (.inl (.inr (.inr ⟨e,hgt,row,ordinary⟩)))

#print axioms fa_pre_no_shared2039
#print axioms fa_pre_no_twoLite2039
#print axioms pre_no_checkPlan2039
#print axioms pre_no_acceptsV2039
#print axioms pre_no_earlier_vrow2039
end RectangularH3.DotFiniteNarrow2039
