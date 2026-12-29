import Exact866
namespace RectangularH3.Upper.Ridge.Fine.Mini.Stair
set_option Elab.async false
set_option maxHeartbeats 680000000
set_option maxRecDepth 169000

def step (w:Nat) : Nat → Nat
| 0=>0
| n+1=>step w n+(w-n)

def small (l e c r j u:Nat) : Bool :=
  (List.range (2*j)).all fun w=>
    decide (w=1 ∨ w=2) || Exact.localTest e c r w (charge705 l j w) w
      (if w=0 then e else min (min e (w+u*(w-2))) (step w (u+1)))

def test (a b c j u:Nat):Bool :=
  let l:=a+b-2
  let r:=(a*b*c+(a+b+c-2)-1)/(a+b+c-2)
  let e:=a*b-r
  decide (48≤a ∧ 48≤b ∧ l+5≤c ∧ 8*l<e ∧ e+(j+2)≤r ∧ c*e≤r*l ∧ 9≤j ∧ j≤15 ∧
    2≤u ∧ u≤j ∧ e≤(u+1)*(l-(u+1)+1) ∧ e≤(j+1)*(l-(j+1)+1)) &&
  Flight.fund a b j e e && small l e c r j u &&
  (decide (Exact.classic l e c j) || Exact.large l e c r j)
end RectangularH3.Upper.Ridge.Fine.Mini.Stair
