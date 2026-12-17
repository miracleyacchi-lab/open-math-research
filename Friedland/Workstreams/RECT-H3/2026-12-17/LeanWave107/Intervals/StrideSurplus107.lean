import StrideRank107

namespace RectangularH3.EarlyTransport46

/-- Convert a symbolic signed remainder back to the physical Nat budget. -/
theorem stride_budget107 {a p h m s : Nat}
    (ha : 1≤a) (hp : p≤1) (hm : 1≤m) (hs : strideSlack107 a p h m = (s:Int)) :
    let b := 2*m-p
    s+a*b*(a+b+1)=(a*m+h)*(2*a+2*b-1) := by
  let b := 2*m-p
  have hform := stride_slack_formula107 (h:=h) ha hp hm
  rw [hs] at hform
  apply Int.ofNat.inj
  change (s:Int)+(a:Int)*(b:Int)*((a+b+1 : Nat):Int) =
    ((a*m+h : Nat):Int)*((2*a+2*b-1 : Nat):Int)
  dsimp only [b]
  omega

#print axioms stride_budget107
end RectangularH3.EarlyTransport46
