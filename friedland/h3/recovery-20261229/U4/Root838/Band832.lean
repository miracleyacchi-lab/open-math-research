import Mini812
namespace RectangularH3.Upper.Ridge.Fine.Mini.Band
set_option Elab.async false
set_option maxHeartbeats 480000000
set_option maxRecDepth 165000
def scale (c m y:Nat) := max 1 ((c*y+m-1)/m)
def upper (c k h w : Nat) :=
  k*(w/c) + max ((c-1)*h/(2*c)) (k+(w%c-1)*h/(2*c)) + 1
def lower (c k h w : Nat) :=
  k*(w/c) + min k ((w%c)*h/(2*c))
def budget (c m k h s : Nat) :=
  2*upper c k h (s*m)+10 ≤ k*(k-1)+2*lower c k h ((s+1)*m)
instance (c m k h s : Nat) : Decidable (budget c m k h s) := by unfold budget;infer_instance
def test (s a b c r : Nat) : Prop :=
  let l:=a+b-2
  let k:=r/c
  let m:=r%c
  let y:=a*b-r-l*k
  let h:=scale c m y
  1≤s ∧ 5*(s+3)≤c ∧ a≤b ∧ 5≤k ∧ 2*(k+1)≤a ∧ 3*(k+1)+3≤b ∧
    0<h ∧ h≤c ∧ h≤l ∧ c*y≤m*h ∧ budget c m k h s
instance (s a b c r : Nat) : Decidable (test s a b c r) := by
  unfold test;dsimp only;infer_instance
def pay (a b l e:Nat) : Prop :=
  let r:=a*b-e
  let c:=r*l/e
  (e+1)*(l+c)≤a*b*l ∨ test 1 a b c r ∨ test 2 a b c r
instance (a b l e:Nat) : Decidable (pay a b l e) := by unfold pay;dsimp only;infer_instance

def atom (a b l j f h:Nat) : Bool :=
  cell812 a b l j f h || (decide (f=h) && decide (pay a b l (j*l-h)))

def walk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,a,b,l,j,f,h => atom a b l j f h
  | t+1,a,b,l,j,f,h =>
    atom a b l j f h ||
    (decide (f<h) && walk t a b l j f ((f+h)/2) && walk t a b l j ((f+h)/2+1) h)

def start (a b l j:Nat) : Nat :=
  let peak:=if 200≤l then 15*l-73 else 14*l+(l-172)/2
  max ((j+1)*(j+2)+l/12+1) (j*l-min peak (a*b*l/(3*l-53)))

def row (a l j:Nat) : Bool :=
  let b:=l+2-a
  let f:=start a b l j
  let h:=high 14 j l
  decide (b<a ∨ 169<b ∨ h<f ∨ (j=17 ∧ l<200)) || walk 10 a b l j f h

def page (l j:Nat) : Bool := (List.range 61).all fun v=>row (v+48) l j
def piece (n j:Nat) : Bool := (List.range 4).all fun t=>page (172+4*n+t) j
def cases (n:Nat) : Bool := piece n 16 && piece n 17
end RectangularH3.Upper.Ridge.Fine.Mini.Band
