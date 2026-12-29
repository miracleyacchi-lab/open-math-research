import Pilot857
import Band832
namespace RectangularH3.Upper.Ridge.Fine.Mini.Exact
set_option Elab.async false
set_option maxHeartbeats 210000000
set_option maxRecDepth 160000

def localTest (e c r w B lo hi:Nat) : Bool :=
  let q:=r*w/c
  let v:=vertex (e+c) B lo (min q hi)
  let z:=vertex e B (max lo (q+1)) hi
  (decide (min q hi<lo) || decide ((e+c)*v+B*w<1+r*w+v*v+B*v)) &&
    (decide (hi<max lo (q+1)) || decide (e*z+B*w<z*z+B*z))

def left (l e c r w:Nat) := (1+r*w-(l*w+w*(e-w))+(c-l-1))/(c-l)
def right (l e w:Nat) := w+w*(e-w)/l

def large (l e c r j:Nat) : Bool :=
  (List.range (l-2*j)).all fun i=>
    let w:=2*j+i
    localTest e c r w ((j+1)*(l-w)) (left l e c r w) (right l e w)

def small (l e c r j u:Nat) : Bool :=
  (List.range (2*j)).all fun w=>
    decide (w=1 ∨ w=2) || localTest e c r w (charge705 l j w) w
      (if w=0 then e else min e (w+u*(w-2)))

def classic (l e c j:Nat) : Prop :=
  e≤j*l ∧ e*e≤(j+1)*l*(e-l) ∧ l*l≤(j*l-e)*(c-l) ∧ l*l≤(e-l)*(c-l)
instance (l e c j:Nat) : Decidable (classic l e c j) := by unfold classic;infer_instance

def stage (a b l e c r j u:Nat) : Bool :=
  decide (9≤j ∧ j≤15 ∧ 2≤u ∧ u≤j ∧ e≤(u+1)*(l-(u+1)+1) ∧ e≤(j+1)*(l-(j+1)+1)) &&
  Flight.fund a b j e e && small l e c r j u && (decide (classic l e c j) || large l e c r j)

def useJ (a b l e c r j:Nat) : Bool :=
  stage a b l e c r j (if e≤j*(l-j+1) then j-1 else j)

def batch (a b l e c r:Nat) : Prop :=
  let s:=e/l
  let y:=e-s*l
  let v:=r-c*s
  let k:=y+s*(s-1)
  2*l≤c ∧ 4≤s ∧ r+(s*l+y)=a*b ∧ y+s*(s+1)<l ∧ 0<v ∧ 2*v≤c ∧ c*s+v=r ∧
    v*(k-l/2)+(c-2*v)*((k+1)/2)≤c*(s*(s-1)/2)
instance (a b l e c r:Nat) : Decidable (batch a b l e c r):=by unfold batch;dsimp only;infer_instance

def wide (a b l e c r:Nat) : Prop :=
  let k:=e/l
  let y:=e%l
  let m:=r-c*k
  3*l≤2*c ∧ (y=0 ∨ l+11≤k*(k-1)+2*min k y ∨
    (4≤k ∧ l≤y+k*(k+1) ∧ y+k*(k-1)+3≤(a-2*k-1)*((b-k-1)/(k+1)) ∧
      c*y+m*((y+k*(k-1)+2*k-l)%2)+(c-m)*((y+k*(k-1))%2)≤m*l))
instance (a b l e c r:Nat) : Decidable (wide a b l e c r):=by unfold wide;dsimp only;infer_instance

def gate (a b l e c r s:Nat) : Bool :=
  decide (batch a b l e c r ∨ wide a b l e c r) ||
  useJ a b l e c r (s+2) || useJ a b l e c r (s+1) ||
  (List.range (c/5)).any (fun i=>decide (Band.test (i+1) a b c r))

def five : List (Nat×Nat×Nat) := [(48,48,186),(48,49,191),(48,50,199),(48,50,196),(48,53,210)]

def item (a b l e:Nat) : Bool :=
  let r:=a*b-e
  let c:=r*l/e
  decide ((e+1)*(l+c)≤a*b*l ∨ e%a=0 ∨ e%b=0 ∨ (a,b,c)∈five) || gate a b l e c r 8

def page (l:Nat) : Bool := (List.range (l-93)).all fun i=>
  let a:=48+i
  let b:=l+2-a
  decide (b<a) || (List.range (l-73)).all (fun t=>item a b l (8*l+1+t))
end RectangularH3.Upper.Ridge.Fine.Mini.Exact
