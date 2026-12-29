import Init
namespace RectangularH3.Upper.Ridge.Windows
set_option Elab.async false
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000

def low (s j l : Nat) :=
  max (if j=s+2 then l+60 else 2*l+60) ((j+1)*(j+2))
def high (s j l : Nat) :=
  if j=s+2 then 2*l+60 else l+j*(j+1)+l/(s-2)+1

def side (b B j m G d : Nat) : Bool :=
  decide (G≤j+(j-d)*b ∨
    m*(d*j)+(b-1)*(d+1-j)+min G ((j+1-d)*B+j)*(d-1)≤(b-1)*m)

def short (a b B j m H : Nat) : Bool :=
  let G:=H-(a-2)*j
  decide (H≤(a-2)*j+j) ||
   (decide (j*j≤2*(b-1) ∧ G+j*j+2≤2*b+j) && side b B j m G j && side b B j m G (j-1))

def full (A b B j m F H : Nat) : Bool :=
  let n:=b-1
  let v:=((A-2)*j+j-F)/b+1
  let p:=(j*j+n-1)/n
  let u:=v-1+p
  let T:=m+1-(v+u)
  let h:=(B-1)*u/T+1
  let R:=min j ((H+v+m-(2+j*j))/m)
  decide ((A-2)*j+j<F) ||
    decide (0<T ∧ j+v<m+(j+1) ∧ p≤j ∧ (j+v)*R+j+h≤n)

def pass (s j a A b B : Nat) : Bool :=
  let L:=a+b-2
  let U:=A+B-2
  let F:=low s j L
  let H:=high s j U
  let m:=a-(j+1)
  decide (B<a ∨ (A-3*s)*B+180<3*s*(a-20) ∨ U+3*s+12<s*s ∨ H<F) ||
    (decide (3*(j-2)<a) && short a b B j m H && full A b B j m F H)

def left (a A b B : Nat) : Bool := decide ((B-b)*a<(A-a)*b*2)

def cover : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,s,j,a,A,b,B => pass s j a A b B
  | t+1,s,j,a,A,b,B =>
    pass s j a A b B ||
    if left a A b B then
      cover t s j a ((a+A)/2) b B && cover t s j ((a+A)/2+1) A b B
    else
      cover t s j a A b ((b+B)/2) && cover t s j a A ((b+B)/2+1) B

def sheet (s : Nat) : Bool :=
  let a:=3*s+1
  let A:=21*(s+1)-1
  let B:=4*((s+5)*(s+5))-1
  cover 40 s (s+2) a A a B && cover 40 s (s+3) a A a B

end RectangularH3.Upper.Ridge.Windows
