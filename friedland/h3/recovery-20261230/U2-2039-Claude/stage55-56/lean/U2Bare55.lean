import Init
namespace RectangularH3.U2Jan.Bare55
set_option Elab.async false
set_option maxRecDepth 50000
variable {a b c d l r e j t:Nat}
namespace Hall19
def V (a j d q : Nat) := min (a-d) (a-(1+(j+1-q)*(d-1)))

def P (a j d q : Nat) := min (V a j d q) (min q j)

def U (a j d q : Nat) := min (V a j d q) (a-(j+1))

def H (a j d q : Nat) := min (V a j d q) (P a j d q+U a j d q)

/-- After removing a column of maximal height d there are x tall and y
short columns. These are the three cut capacities for two integral supplies. -/
def after (d x y : Nat) (f:Nat→Nat) := x*f d+y*f (d-1)

def Feasible (a b E j : Nat) : Prop :=
  let d:=(E+j)/b+1
  let x:=(E+j)%b
  let y:=b-(x+1)
  let need:=j*d*(a-(j+1))
  2≤d ∧ d≤a ∧
  1+(j+1-d)*(d-1)≤a ∧
  (0<y → 1+(j+1-(d-1))*(d-1)≤a) ∧
  j*j≤after d x y (P a j d) ∧
  need≤after d x y (U a j d) ∧
  j*j+need≤after d x y (H a j d)

end Hall19
def mark53 (e d l:Nat):Nat:=if e+1=d*d then d else (e*e-1)/(d*l)

def Can53 (a b l e d r j t:Nat):Prop:=
  0<j ∧ j+1<a ∧ j+1+t≤r ∧ t≤a-(j+1) ∧
  e≤2*((b-(j+1))+(a-(j+1)-t)) ∧
  (j+1)*e≤r ∧ e*e≤r*min d l ∧
  (e*e≤(j+1)*d*l ∨ (j=d ∧ e+1=d*d)) ∧
  Hall19.Feasible a b (e+t) j

instance decCan53 : Decidable (Can53 a b l e d r j t):=by
  unfold Can53 Hall19.Feasible
  infer_instance

def corr53 (a b l e d r:Nat):Prop:=
  let k:=max ((e*e+(d*l-1))/(d*l)) ((e*r+(d*(r-e)-1))/(d*(r-e)))
  let t:=(k+(a-2-1))/(a-2)
  let D:=d+(a-2)
  d≤l ∧ 2*e≤r ∧ t*D≤b-k ∧ D+t*d≤b-k
instance decCorr53 : Decidable (corr53 a b l e d r):=by unfold corr53;infer_instance

def covers53 (a b l e d r:Nat):Bool:=
  let j:=mark53 e d l
  let t:=j*j+2-(e+j)
  decide (Can53 a b l e d r j t) || decide (corr53 a b l e d r)

def check54 (f:Nat→Bool):Nat→Bool
  | 0=>true
  | n+1=>check54 f n && f n

def last54 (a b:Nat) : Nat := if b<57 then 3*b-(a+b-2) else (a+b-3)/3
def checkD54 (a b d:Nat):Bool:=
  let l:=a+b-2
  let e:=l+d
  decide (d*d≤e) || covers53 a b l e d (a*b-e)

def checkB54 (a0 b:Nat):Bool:=
  check54 (fun i=>check54 (checkD54 (a0+i) b) (last54 (a0+i) b+1)) (b+1-a0)

def run54 (a0 b0 n:Nat):Bool:=
  check54 (fun u=>checkB54 a0 (b0+u)) n

end RectangularH3.U2Jan.Bare55
