import Windows762
namespace RectangularH3.Upper.Ridge.Fine
set_option Elab.async false
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000

def low (s j l : Nat) :=
  max (if j=s+2 then l+72 else 2*l+72) ((j+1)*(j+2))
def high (s j l : Nat) :=
  if j=s+2 then 2*l+72 else l+j*(j+1)+l/(s-2)+1

def side (b B j m G d : Nat) : Bool :=
  decide (G≤j+(j-d)*b ∨
    m*(d*j)+j*j+min G ((j+1-d)*B+j)*(d-2)≤(b-1)*m)

def short (a b B j m H : Nat) : Bool :=
  let G:=H-(a-2)*j
  decide (H≤(a-2)*j+j) ||
   (decide (j*j≤b-1 ∧ G+j*j+2≤2*b+j) && side b B j m G j && side b B j m G (j-1))

def bisect : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,A,b,B,j,m,F,H => Windows.full A b B j m F H
  | t+1,A,b,B,j,m,F,H =>
    Windows.full A b B j m F H ||
    (bisect t A b B j m F ((F+H)/2) && bisect t A b B j m ((F+H)/2+1) H)

def pass (s j a A b B : Nat) : Bool :=
  let L:=a+b-2
  let U:=A+B-2
  let F:=low s j L
  let H:=high s j U
  let m:=a-(j+1)
  decide (B<a ∨ (A-3*s)*B+216<3*s*(a-20) ∨ U+3*s+12<s*s ∨ H<F) ||
    (decide (3*(j-2)<a) && short a b B j m H && bisect 3 A b B j m F H)

def left (a A b B : Nat) : Bool := decide ((B-b)*a<(A-a)*b*2)

def cover : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,s,j,a,A,b,B => pass s j a A b B
  | t+1,s,j,a,A,b,B =>
    pass s j a A b B ||
    if left a A b B then
      cover t s j a ((a+A)/2) b B && cover t s j ((a+A)/2+1) A b B
    else
      cover t s j a A b ((b+B)/2) && cover t s j a A ((b+B)/2+1) B

def cut : Nat → Nat
  | 8 | 9 | 10 => 170
  | 11 => 174
  | 12 => 233
  | 13 => 265
  | 14 => 299
  | 15 => 336
  | 16 => 373
  | 17 => 413
  | 18 => 327
  | 19 => 304
  | 20 => 317
  | 21 => 326
  | _ => 67

def sheet (s : Nat) : Bool :=
  let a:=max 48 (3*s+1)
  let A:=21*(s+1)-1
  let B:=4*((s+5)*(s+5))-1
  cover 40 s (s+2) a A (cut s) B && cover 40 s (s+3) a A (cut s) B

end RectangularH3.Upper.Ridge.Fine
