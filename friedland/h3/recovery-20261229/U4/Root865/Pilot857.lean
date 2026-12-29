import Mini812
namespace RectangularH3.Upper.Ridge.Fine.Mini.Flight
set_option Elab.async false
set_option maxHeartbeats 680000000
set_option maxRecDepth 164000

def fund (a b j x y:Nat) : Bool :=
  let n:=b-1
  let m:=a-(j+1)
  let d:=(y+j)/b+1
  let N:=x+(j+1)-d-n*j
  let z:=N/m
  let D:=(z+1)*m-N
  let p:=(j*j+n-1)/n
  let v:=n*(d-(j+1))+j*j
  decide (j*b≤x+j ∧ j*j≤n*p) &&
    (decide (p≤j ∧ d-j+(d-(j+1)+p)≤m ∧
           v≤m*(n-((d-1)*(j-z)+j)) ∧ (d-1)*(j-z)+j≤n) ||
     decide (p+1≤j ∧ D≤n ∧ d-j+1+(d-(j+1)+p+(d-1))≤m ∧
           v+(d-1)*D≤m*(n-((d-1)*(j-(z+1))+j)) ∧ (d-1)*(j-(z+1))+j≤n))

def rise (l c y j:Nat) : Bool :=
  decide (2*(y*y)+(j+1)*(y-l)*(2*j+3)≤(j+1)*(y-l)*(2*l) ∧ l*l≤(j*l-y)*(c-l))

def quick (a b l x y j:Nat) : Bool :=
  decide (9≤j ∧ j≤15) && rise l ((a*b-y)*l/y) y j && fund a b j x y

def alt (a b l x y j:Nat) : Bool :=
  let c:=(a*b-y)*l/y
  decide (9≤j ∧ j≤15 ∧ y≤(j+1)*(l-j) ∧ y≤j*l ∧ y*y≤(j+1)*l*(y-l) ∧ l*l≤(j*l-y)*(c-l)) &&
    fund a b j x y && scan717 l y ((a*b-x)*l/x) (a*b-y) j

def fake (a b l e:Nat) : Bool :=
  let r:=a*b-e
  let c:=r*l/e
  let k:=e/l
  let v:=e%l
  decide ((e+1)*(l+c)≤a*b*l ∨ c*(k+1)≤r ∨ v=0 ∨ l+11≤k*(k-1)+2*min k v)

def good (a b l x y:Nat) : Bool :=
  let j:=y/l+2
  (decide (x=y) && fake a b l y) ||
  quick a b l x y j || quick a b l x y (j+1) || quick a b l x y (j+2) ||
  (decide (y≤x+5) && (alt a b l x y j || alt a b l x y (j+1) || alt a b l x y (j-1)))

def walk : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,a,b,l,x,y => good a b l x y
  | t+1,a,b,l,x,y =>
    good a b l x y ||
    (decide (x<y) && walk t a b l x ((x+y)/2) && walk t a b l ((x+y)/2+1) y)

def first (s:Nat):Nat := if s=8 then 107 else if s=9 then 117 else if s=10 then 125 else 137

def row (s l a:Nat) : Bool :=
  let b:=l+2-a
  let x:=max (8*l+1) (s*l-72)
  let y:=min ((s+1)*l-73) (a*b*l/(3*l-53))
  decide (b<a ∨ y<x) || walk 8 a b l x y

def page (s l:Nat) : Bool :=
  decide (l<first s ∨ 215<l) || (List.range 61).all fun i=>row s l (i+48)
def piece (s start len:Nat) : Bool := (List.range len).all (fun i=>page s (start+i))
end RectangularH3.Upper.Ridge.Fine.Mini.Flight
