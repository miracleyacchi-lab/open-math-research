import Window793
namespace RectangularH3.Upper.Ridge.Fine.Mini
set_option Elab.async false
set_option maxHeartbeats 310000000
set_option maxRecDepth 180000
/-- The compact checker mirrors exactly the existing ticket and width tests.
    Equality with the imported predicates is proved before using the results. -/
def vertex (A B lo hi : Nat) := max lo (min hi ((A-B)/2))
def safe652 (m n j d w N F : Nat) : Prop :=
  let z:=N/m
  let A:=n-z-d*(j-z)
  z<j ∧ z+d*(j-z)≤n ∧ F≤m*A+(N-m*z)*(d-1) ∧
    (w*(A+(d-1))+(A+(d-1)+z)*(d-j+1)<m*A+(N-m*z)*(d-1)+(A+(d-1)-1) ∨
      w*A+(A+(d-1)+z)*(d-j+1)<m*A+(A+(d-1)-1))
instance decSafe652 (m n j d w N F : Nat) : Decidable (safe652 m n j d w N F) := by
  unfold safe652;dsimp only;infer_instance
def ticket654 (a b E j : Nat) : Prop :=
  let d:=(E+j)/b+1
  let n:=b-1
  let m:=a-(j+1)
  let x:=j*j-n
  let fee:=n*(d-j)+x
  let w:=d-j+(d-j+1)-1
  2≤j ∧ j+1<a ∧ a≤b ∧ j+1≤d ∧ d+2≤a ∧ x≤n ∧
    safe652 m n j d w (E+(j+1)-d-n*j) fee ∧ safe652 m n j d w (E+(j+1)-(d-1)-n*j) fee
instance decTicket654 (a b E j : Nat) : Decidable (ticket654 a b E j) := by
  unfold ticket654;dsimp only;infer_instance
def charge705 (l j w : Nat) : Nat := (j+1)*(l-w-(j-((w/2)-(j+1)%2*((w/2)%2))))
def test812 (e c r w B hi:Nat) : Bool :=
  let q:=r*w/c
  let v:=vertex (e+c) B w (min q hi)
  let z:=vertex e B (max w (q+1)) hi
  (decide (min q hi<w) || decide ((e+c)*v+B*w<1+r*w+v*v+B*v)) &&
    (decide (hi<max w (q+1)) || decide (e*z+B*w<z*z+B*z))

def probe812 (l e c r j w:Nat) : Bool :=
  decide (w=1) || decide (w=2) || test812 e c r w (charge705 l j w)
    (if w=0 then e else min e (w+j*(w-2)))

def scan717 (l e c r j:Nat) : Bool :=
  (List.range (2*j)).all (probe812 l e c r j)
def last812 (a b l j x y : Nat) : Bool :=
  let c:=(a*b-y)*l/y
  let C:=(a*b-x)*l/x
  decide (0<x ∧ y≤(j+1)*(l-(j+1)+1) ∧ y≤j*l ∧ y*y≤(j+1)*l*(x-l) ∧
    l*l≤(j*l-y)*(c-l) ∧ l*l≤(x-l)*(c-l)) && scan717 l y C (a*b-y) j

def rescue812 (a b l j f h:Nat) : Bool :=
  let x:=j*l-h
  let y:=j*l-f
  decide (l≤f ∧ (j-1)*b≤x+(j-1)) &&
  full793 a b b (j-1) (a-j) (f-l) (h-l) &&
  last812 a b l (j-1) x y

def cell812 (a b l j f h:Nat) : Bool :=
  decide (h<f) || full793 a b b j (a-(j+1)) f h ||
  rescue812 a b l j f h || (decide (f=h) && decide (ticket654 a b (j*l-f) j))

def walk812 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,a,b,l,j,f,h => cell812 a b l j f h
  | t+1,a,b,l,j,f,h =>
    cell812 a b l j f h ||
    (decide (f<h) && walk812 t a b l j f ((f+h)/2) && walk812 t a b l j ((f+h)/2+1) h)

def gate812 (s j a A b B : Nat) : Bool :=
  let l:=a+b-2
  let u:=A+B-2
  let f:=low s j l
  let h:=high s j u
  let m:=a-(j+1)
  decide (B<a ∨ (A-3*s)*B+216<3*s*(a-20) ∨ u<216 ∨ u<floor783 s j ∨ h<f) ||
    (decide (3*(j-2)<a) && short a b B j m h && (step793 4 A b B j m f h ||
      (decide (a=A ∧ b=B) && walk812 11 a b l j (max (max f ((j+1)*(j+2)+l/(s-2)+1)) (j*l-a*b*l/(3*l-53))) h)))

def search812 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,s,j,a,A,b,B => gate812 s j a A b B
  | t+1,s,j,a,A,b,B =>
    gate812 s j a A b B ||
    if left a A b B then
      search812 t s j a ((a+A)/2) b B && search812 t s j ((a+A)/2+1) A b B
    else
      search812 t s j a A b ((b+B)/2) && search812 t s j a A ((b+B)/2+1) B

def book812 (s:Nat):Bool:=
  let a:=max 48 (3*s+1)
  let B:=cut s - 1
  search812 36 s (s+2) a B a B && search812 36 s (s+3) a B a B

end RectangularH3.Upper.Ridge.Fine.Mini
