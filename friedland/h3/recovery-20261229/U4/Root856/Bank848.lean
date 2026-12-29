import Band832
namespace RectangularH3.Upper.Ridge.Fine.Mini.Bank12
open Band
set_option Elab.async false
set_option maxHeartbeats 410000000
set_option maxRecDepth 155000

def ids : List (Nat×Nat×Nat) := [(50,97,261),(51,96,266),(51,96,267),(52,95,270),(51,97,269),(51,97,270),(51,97,271),(52,96,273),(52,96,274),(53,95,277),(51,98,271),(51,98,272),(52,97,276),(52,97,277),(53,96,280),(52,98,279),(52,98,280),(53,97,283),(75,75,315),(53,98,286),(62,89,308),(65,86,315),(76,76,326),(65,88,323),(76,77,330),(76,78,332),(77,77,332),(77,77,338),(77,78,341),(78,78,347),(78,78,348),(48,80,208),(76,76,325)]

def pay (a b l e:Nat) : Bool :=
  let r:=a*b-e
  let c:=r*l/e
  decide ((e+1)*(l+c)≤a*b*l ∨ (c*12≤r ∧ e≤l*12)) ||
   (List.range 60).any (fun i=>decide (Band.test (i+1) a b c r)) || decide ((a,b,c)∈ids)

def atom (a b l j f h:Nat) : Bool :=
  (decide (f=h) && pay a b l (j*l-h)) || cell812 a b l j f h

def walk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,a,b,l,j,f,h => atom a b l j f h
  | t+1,a,b,l,j,f,h =>
    atom a b l j f h ||
    (decide (f<h) && walk t a b l j f ((f+h)/2) && walk t a b l j ((f+h)/2+1) h)

def start (a b l j:Nat) : Nat :=
  let peak:=if 146≤l then 13*l-73 else 12*l+(l-122)/2
  max (max (low 12 j l) ((j+1)*(j+2)+l/10+1)) (j*l-min peak (a*b*l/(3*l-53)))

def row (a l j:Nat) : Bool :=
  let b:=l+2-a
  let f:=start a b l j
  let h:=high 12 j l
  decide (b<a ∨ 169<b ∨ h<f) || walk 10 a b l j f h

def page (l j:Nat) : Bool := (List.range 61).all fun v=>row (v+48) l j
def piece (n j:Nat) : Bool := (List.range 2).all fun t=>page (122+2*n+t) j
def cases (n:Nat) : Bool := piece n 14 && piece n 15
end RectangularH3.Upper.Ridge.Fine.Mini.Bank12
