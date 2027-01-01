import U2Table74
namespace RectangularH3.U2Jan.Bare55
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000

def plain157 (a b d:Nat):Bool:=
  let l:=a+b-2
  let e:=l+d
  let j:=mark53 e d l
  let x:=min (a-(j+1)) (l-2*j-(e+1)/2)
  checkD54 a b d ||
    decide (5≤d ∧ 2*b≤e ∧ d*(d-1)≤e ∧ e+1≠d*d) ||
    decide (Can53 a b l e d (a*b-e) j x)

def left157 (b d:Nat):Prop:=
  (d=10 ∧ (b=37 ∨ b=38 ∨ b=44 ∨ b=46 ∨ b=47)) ∨
    (b=55 ∧ d=75) ∨ (b=56 ∧ (d=76 ∨ d=77))
instance decLeft (b d:Nat):Decidable (left157 b d):=by unfold left157;infer_instance

def search157 (a:Nat) (f:Nat→Nat→Bool):Bool:=
  check54 (fun i=>let b:=a+i
    check54 (fun d=>plain157 a b d || f b d) (3*b-(a+b-2)+1)) (57-a)
theorem rows157:search157 37 (fun b d=>decide (left157 b d))=true:=by decide +kernel
#print axioms rows157
end RectangularH3.U2Jan.Bare55
