import Window793
import Clip717
namespace RectangularH3.Upper.Ridge.Fine
open Move
set_option Elab.async false
set_option maxHeartbeats 360000000
set_option maxRecDepth 180000

def last807 (a b l j x y : ℕ) : Bool :=
  let c:=(a*b-y)*l/y
  let C:=(a*b-x)*l/x
  decide (0<x ∧ y≤(j+1)*(l-(j+1)+1) ∧ y≤j*l ∧ y*y≤(j+1)*l*(x-l) ∧
    l*l≤(j*l-y)*(c-l) ∧ l*l≤(x-l)*(c-l)) && scan717 l y C (a*b-y) j

def rescue807 (a b l j f h:ℕ) : Bool :=
  let x:=j*l-h
  let y:=j*l-f
  decide (l≤f ∧ (j-1)*b≤x+(j-1)) &&
  full793 a b b (j-1) (a-j) (f-l) (h-l) &&
  last807 a b l (j-1) x y

def cell807 (a b l j f h:ℕ) : Bool :=
  decide (h<f) || full793 a b b j (a-(j+1)) f h ||
  rescue807 a b l j f h || (decide (f=h) && decide (ticket654 a b (j*l-f) j))

def walk807 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,a,b,l,j,f,h => cell807 a b l j f h
  | t+1,a,b,l,j,f,h =>
    cell807 a b l j f h ||
    (decide (f<h) && walk807 t a b l j f ((f+h)/2) && walk807 t a b l j ((f+h)/2+1) h)

def gate807 (s j a A b B : Nat) : Bool :=
  let l:=a+b-2
  let u:=A+B-2
  let f:=low s j l
  let h:=high s j u
  let m:=a-(j+1)
  decide (B<a ∨ (A-3*s)*B+216<3*s*(a-20) ∨ u<216 ∨ u<floor783 s j ∨ h<f) ||
    (decide (3*(j-2)<a) && short a b B j m h && (step793 4 A b B j m f h ||
      (decide (a=A ∧ b=B) && walk807 11 a b l j (max f ((j+1)*(j+2)+l/(s-2)+1)) h)))

def search807 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,s,j,a,A,b,B => gate807 s j a A b B
  | t+1,s,j,a,A,b,B =>
    gate807 s j a A b B ||
    if left a A b B then
      search807 t s j a ((a+A)/2) b B && search807 t s j ((a+A)/2+1) A b B
    else
      search807 t s j a A b ((b+B)/2) && search807 t s j a A ((b+B)/2+1) B

def book807 (s:Nat):Bool:=
  let a:=max 48 (3*s+1)
  let B:=cut s - 1
  search807 36 s (s+2) a B a B && search807 36 s (s+3) a B a B

end RectangularH3.Upper.Ridge.Fine
