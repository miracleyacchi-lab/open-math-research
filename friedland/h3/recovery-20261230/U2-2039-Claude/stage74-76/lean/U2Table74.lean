import U2Bare55
namespace RectangularH3.U2Jan.Bare55
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 65000

def charge74 (a b d:Nat):Bool:=
  let l:=a+b-2
  let e:=l+d
  let j:=mark53 e d l
  let x:=min (a-(j+1)) (l-2*j-(e+1)/2)
  checkD54 a b d ||
    decide (5≤d ∧ 2*b≤e ∧ d*(d-1)≤e ∧ e+1≠d*d) ||
    decide (Can53 a b l e d (a*b-e) j x) ||
    decide (a+b=81 ∧ d=10)

def table74 (b0 n:Nat):Bool:=
  check54 (fun i=>let b:=b0+i
    check54 (fun j=>check54 (charge74 (38+j) b) (3*b-(38+j+b-2)+1)) (min 6 (b+1-38))) n

theorem low74 : table74 38 7=true:=by decide +kernel
#print axioms low74
theorem mid74 : table74 45 6=true:=by decide +kernel
#print axioms mid74
theorem high74 : table74 51 6=true:=by decide +kernel
#print axioms high74
end RectangularH3.U2Jan.Bare55
