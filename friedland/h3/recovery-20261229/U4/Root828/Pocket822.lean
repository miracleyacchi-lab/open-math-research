import Mini812
namespace RectangularH3.Upper.Ridge.Fine.Mini
set_option Elab.async false
set_option maxRecDepth 180000
set_option maxHeartbeats 560000000

def start822 (a b l:Nat) : Nat :=
  max (2*l-(l-200)/2) (17*l-a*b*l/(3*l-53))

def missing822 (a b:Nat) : Nat × Nat :=
  if a=87 ∧ b=115 then (419,421) else
  if a=88 ∧ b=114 then (421,421) else
  if a=89 ∧ b=114 then (423,423) else (1000,1000)

def row822 (a l:Nat) : Bool :=
  let b:=l+2-a
  let f:=start822 a b l
  let h:=2*l+72
  let z:=missing822 a b
  decide (b<a ∨ 169<b ∨ h<f) ||
    (decide (17*b≤15*l-72+17) &&
      walk812 8 a b l 17 f (min h (z.1-1)) &&
      (decide (h≤z.2) || walk812 8 a b l 17 (z.2+1) h))

def page822 (l:Nat) : Bool := (List.range 61).all fun v=>row822 (v+48) l
def piece822 (n:Nat) : Bool := (List.range 4).all fun t=>page822 (200+4*n+t)

end RectangularH3.Upper.Ridge.Fine.Mini
