import Screen705
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 160000000
set_option maxRecDepth 160000
set_option exponentiation.threshold 32000000

def switch707 (a b l e : ℕ) : Bool :=
  decide (ticket654 a b e 8) ||
    (decide (ticket654 a b e 7 ∧ pay700 l e ((a*b-e)*l/e) 7) && scan705 l e ((a*b-e)*l/e) (a*b-e) 7)
def line707 (a : ℕ) : Bool :=
  (List.range (79-a)).all fun i=>
    let b:=a+i
    let l:=L a b
    (List.range l).all fun v=>switch707 a b l (6*l+1+v)

end RectangularH3.Upper.Ridge
