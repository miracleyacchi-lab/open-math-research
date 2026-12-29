import Page783
namespace RectangularH3.Upper.Ridge.Fine
set_option Elab.async false
set_option maxHeartbeats 320000000
set_option maxRecDepth 150000

def ceilings : Nat → Nat × Nat × Nat
  | 8 => (108,169,215)
  | 9 => (108,169,215)
  | 10 => (108,169,215)
  | 11 => (108,173,216)
  | 12 => (119,175,236)
  | 13 => (129,188,256)
  | 14 => (139,281,327)
  | 15 => (135,316,363)
  | 16 => (138,258,310)
  | 17 => (141,248,308)
  | _ => (0,0,0)
def keep793 (s a b : Nat) : Prop :=
  a≤(ceilings s).1 ∧ b≤(ceilings s).2.1 ∧ a+b-2≤(ceilings s).2.2
instance (s a b:Nat) : Decidable (keep793 s a b) := by unfold keep793;infer_instance

def full793 (A b B j m F H : Nat) : Bool :=
  let n:=b-1
  let v:=((A-2)*j+j-F)/b+1
  let p:=(j*j+n-1)/n
  let u:=v-1+p
  let h:=((B-1)*(v-1)+j*j+m-1)/m
  let R:=min j ((H+v+m-(2+j*j))/m)
  decide ((A-2)*j+j<F) ||
    decide (v+u≤m ∧ p≤j ∧ (j+v-1)*R+j+h≤n)

def step793 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,A,b,B,j,m,F,H => full793 A b B j m F H
  | t+1,A,b,B,j,m,F,H =>
    full793 A b B j m F H ||
    (step793 t A b B j m F ((F+H)/2) && step793 t A b B j m ((F+H)/2+1) H)

def gate793 (s j a A b B : Nat) : Bool :=
  let L:=a+b-2
  let U:=A+B-2
  let F:=low s j L
  let H:=high s j U
  let m:=a-(j+1)
  decide (keep793 s A B ∨ B<a ∨ (A-3*s)*B+216<3*s*(a-20) ∨ U<216 ∨ U<floor783 s j ∨ H<F) ||
    (decide (3*(j-2)<a) && short a b B j m H && step793 4 A b B j m F H)

def search793 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,s,j,a,A,b,B => gate793 s j a A b B
  | t+1,s,j,a,A,b,B =>
    gate793 s j a A b B ||
    if left a A b B then
      search793 t s j a ((a+A)/2) b B && search793 t s j ((a+A)/2+1) A b B
    else
      search793 t s j a A b ((b+B)/2) && search793 t s j a A ((b+B)/2+1) B

def book793 (s:Nat):Bool:=
  let a:=max 48 (3*s+1)
  let B:=cut s - 1
  search793 36 s (s+2) a B a B && search793 36 s (s+3) a B a B

end RectangularH3.Upper.Ridge.Fine
