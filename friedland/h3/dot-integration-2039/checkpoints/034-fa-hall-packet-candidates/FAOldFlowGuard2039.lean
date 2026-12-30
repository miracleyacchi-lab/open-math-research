import BoxAA1275
import Flow38

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.Reduction980
set_option Elab.async false
set_option maxHeartbeats 1000000

/-- TwoLite40 is the literal earlier lightweight form of the same gate.
This definitional equality must pass on the restored exact parents. -/
theorem two_lite_exact2039 (a b t : ℕ) :
    TwoLite40.accept a b t ↔ Two38.accept a b t := Iff.rfl

/-- FA ancestry contains the actual earlier sharedPay nonhit. -/
theorem fa_no_shared2039 {a b r : ℕ}
    (h : beyond Unified109.finiteA a b r) :
    ¬ Checked42.sharedPay a b (smallRankHigh0225 a b r) := by
  have p : Checked60.A a b r:=h.1.1.1.1.1.1.1.1.1.1.1
  have q : Checked52.A a b r:=p.1.1.1.1
  have z : Checked47.A a b r:=q.1.1.1.1.1.1.1.1
  exact z.1.2

/-- A positive old Flow38 witness is forbidden by the actual FA scope;
there is no need to reconstruct its GridSpan. -/
theorem fa_no_flow382039 {a b r : ℕ}
    (h : beyond Unified109.finiteA a b r) :
    ¬ Two38.accept a b (smallRankHigh0225 a b r-L a b) := by
  intro paid
  apply fa_no_shared2039 h
  exact .inl (.inr (.inr (.inl ((two_lite_exact2039 _ _ _).mpr paid))))

#print axioms two_lite_exact2039
#print axioms fa_no_shared2039
#print axioms fa_no_flow382039
end RectangularH3.Reduction980
