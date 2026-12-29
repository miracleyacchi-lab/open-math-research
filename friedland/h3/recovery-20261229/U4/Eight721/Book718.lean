import Clip717
namespace RectangularH3.Upper.Ridge.Eight
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 140000
set_option exponentiation.threshold 32000000

def pending : List (ℕ×ℕ×ℕ) := [
  (48,48,222),
  (48,48,221),
  (48,48,220),
  (48,48,219),
  (48,49,227),
  (48,49,226),
  (48,49,225),
  (48,49,224),
  (48,49,223),
  (48,50,232),
  (48,50,231),
  (48,50,230),
  (48,50,229),
  (48,50,228),
  (48,51,237),
  (48,51,236),
  (48,51,235),
  (48,51,234),
  (48,51,233),
  (49,49,232),
  (49,49,231),
  (49,49,230),
  (49,49,229),
  (49,50,237),
  (49,50,236),
  (49,50,235),
  (49,50,234),
  (49,51,243),
  (49,51,242),
  (49,51,241),
  (49,51,240),
  (49,51,239),
  (50,50,243),
  (50,50,242),
  (50,50,241),
  (50,50,240),
  (50,51,248),
  (50,51,247),
  (50,51,246),
  (50,51,245),
  (51,51,253),
  (51,51,252),
  (51,51,251)]
theorem count718 : pending.length=43 ∧ pending.Nodup := by decide +kernel
def endAt (a b l e : ℕ) := (a*b-e)*l/e

def cost (l e c : ℕ) : Prop :=
  450*l≤(44*l-5*e)*(l-3) ∧ 6*l*l+85*e≤5*l*c+102*l
instance (l e c : ℕ) : Decidable (cost l e c) := by unfold cost;infer_instance

def box (a b d lo hi : ℕ) : Prop :=
  let n:=b-1
  let m:=a-10
  let x:=(lo+10-d-n*9)/m
  let y:=(hi+10-(d-1)-n*9)/m
  let A:=n-x-d*(9-x)
  let B:=n-y-d*(9-y)+(d-1)
  let v:=d-9
  10≤d ∧ d+2≤a ∧ y<9 ∧ x+d*(9-x)≤n ∧
    n*v+(9*9-n)≤m*A ∧ (v+(v+1)-1)*A+(B+y)*(v+1)<m*A ∧ v+(v+1)-1≤m
instance (a b d lo hi : ℕ) : Decidable (box a b d lo hi) := by
  unfold box;dsimp only;infer_instance

def point (a b l e : ℕ) : Bool :=
  let c := endAt a b l e
  let r := a*b-e
  decide (a*b*l ≥ (e+1)*(l+c)) ||
    (decide (ticket654 a b e 9) && (decide (cost l e c) || scan717 l e c r 9)) ||
    (decide (ticket654 a b e 8 ∧ pay700 l e c 8) && scan717 l e c r 8) ||
    decide ((a,b,c) ∈ pending)

def low (b l d : ℕ) := max (7*l+1) (b*(d-1)-9)
def upper (b l d : ℕ) := min (8*l) (b*d-10)

def test (a b l d : ℕ) : Bool :=
  let lo:=low b l d
  let hi:=upper b l d
  (decide (box a b d lo hi) && decide (cost l hi (endAt a b l hi))) ||
    (List.range (hi+1-lo)).all fun i=>point a b l (lo+i)

def row (a : ℕ) : Bool :=
  (List.range (120-a)).all fun i=>
    let b:=a+i
    let l:=L a b
    let p:=(7*l+10)/b+1
    (List.range ((8*l+9)/b+2-p)).all fun v=>test a b l (p+v)
#print axioms count718
end RectangularH3.Upper.Ridge.Eight
