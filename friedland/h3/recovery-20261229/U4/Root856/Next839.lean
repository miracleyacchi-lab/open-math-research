import Band832
namespace RectangularH3.Upper.Ridge.Fine.Mini.Next
open Band
set_option Elab.async false
set_option maxHeartbeats 410000000
set_option maxRecDepth 165000

def pay (a b l e:Nat) : Bool :=
  let r:=a*b-e
  let c:=r*l/e
  decide ((e+1)*(l+c)≤a*b*l ∨ (c*13≤r ∧ e≤l*13)) ||
   (List.range 52).any (fun i=>decide (Band.test (i+1) a b c r))

def atom (a b l j f h:Nat) : Bool :=
  cell812 a b l j f h || (decide (f=h) && pay a b l (j*l-h))

def walk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,a,b,l,j,f,h => atom a b l j f h
  | t+1,a,b,l,j,f,h =>
    atom a b l j f h ||
    (decide (f<h) && walk t a b l j f ((f+h)/2) && walk t a b l j ((f+h)/2+1) h)

def start (a b l j:Nat) : Nat :=
  let peak:=if 172≤l then 14*l-73 else 13*l+(l-146)/2
  max ((j+1)*(j+2)+l/11+1) (j*l-min peak (a*b*l/(3*l-53)))

def row (a l j:Nat) : Bool :=
  let b:=l+2-a
  let f:=start a b l j
  let h:=high 13 j l
  decide (b<a ∨ 169<b ∨ h<f ∨ (j=16 ∧ l<172)) || walk 10 a b l j f h

def page (l j:Nat) : Bool := (List.range 61).all fun v=>row (v+48) l j
def piece (n j:Nat) : Bool := (List.range 2).all fun t=>page (146+2*n+t) j
def cases (n:Nat) : Bool := piece n 15 && piece n 16
end RectangularH3.Upper.Ridge.Fine.Mini.Next
