import Fine774
namespace RectangularH3.Upper.Ridge.Fine
set_option Elab.async false
set_option maxHeartbeats 300000000
set_option maxRecDepth 180000

def floor783 (s j:Nat):Nat:=if j=s+2 then s*(s-1)-10 else s*(s+1)-10

def gate783 (s j a A b B : Nat) : Bool :=
  let L:=a+b-2
  let U:=A+B-2
  let F:=low s j L
  let H:=high s j U
  let m:=a-(j+1)
  decide (B<a ∨ (A-3*s)*B+216<3*s*(a-20) ∨ U<floor783 s j ∨ H<F) ||
    (decide (3*(j-2)<a) && short a b B j m H && bisect 4 A b B j m F H)

def search783 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,s,j,a,A,b,B => gate783 s j a A b B
  | t+1,s,j,a,A,b,B =>
    gate783 s j a A b B ||
    if left a A b B then
      search783 t s j a ((a+A)/2) b B && search783 t s j ((a+A)/2+1) A b B
    else
      search783 t s j a A b ((b+B)/2) && search783 t s j a A ((b+B)/2+1) B

def page783 (s:Nat):Bool:=
  let a:=3*s+1
  let B:=cut s - 1
  search783 36 s (s+2) a B a B && search783 36 s (s+3) a B a B

theorem checked783 : page783 19=true ∧ page783 20=true ∧ page783 21=true:=by decide +kernel
#print axioms checked783
end RectangularH3.Upper.Ridge.Fine
