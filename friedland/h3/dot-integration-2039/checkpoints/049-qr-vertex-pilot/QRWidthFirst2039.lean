import V24Widths1137
namespace FAHall2039
open RectangularH3.AppendixQ
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000

/-- Each literal row retains exact k, original canonical form, and
both nonnegative counts. No geometric ordered pair rank asserted. -/
abbrev QRWidthRow2039 := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

def qrWidthOK2039 (row:QRWidthRow2039) : Bool :=
  let (a,b,E,k,n,H,l,h,u,v,x,y):=row
  decide ((a,k,n,H,l,h,u,v) ∈ forms ∧
    k*n+l*x+u*y=b ∧ k*H+h*x+v*y=E ∧
    k*n≤b ∧ k*H≤E ∧
    u*(E-k*H)≤v*(b-k*n) ∧ h*(b-k*n)≤l*(E-k*H))

theorem qrWidthMem2039 {xs:List QRWidthRow2039} {x:QRWidthRow2039}
    (ok:xs.all qrWidthOK2039=true) (mem:x∈xs) :
    qrWidthOK2039 x=true := List.all_eq_true.mp ok _ mem

theorem qrWidthPay2039 {a b E k n H l h u v x y:Nat}
    (ok:qrWidthOK2039 (a,b,E,k,n,H,l,h,u,v,x,y)=true) :
    ∃ x y:Nat, k*n+l*x+u*y=b ∧ k*H+h*x+v*y=E ∧
      k*(a*n-H)+(a*l-h)*x+(a*u-v)*y=a*b-E := by
  unfold qrWidthOK2039 at ok
  dsimp only at ok
  obtain ⟨mem,_,_,w,z,p,q⟩:=of_decide_eq_true ok
  exact widths mem w z p q

def qrWidthRows00:List QRWidthRow2039 := [
  (13, 16, 73, 5, 3, 14, 1, 2, 1, 3, 0, 1),
  (13, 17, 76, 5, 3, 14, 1, 2, 1, 3, 0, 2),
  (13, 17, 75, 5, 3, 14, 1, 2, 1, 3, 1, 1),
  (13, 17, 74, 5, 3, 14, 1, 2, 1, 3, 2, 0),
  (13, 18, 79, 5, 3, 14, 1, 2, 1, 3, 0, 3),
  (13, 18, 77, 5, 3, 14, 1, 2, 1, 3, 2, 1),
  (13, 18, 76, 5, 3, 14, 1, 2, 1, 3, 3, 0),
  (13, 19, 87, 6, 3, 14, 1, 3, 1, 4, 1, 0),
  (13, 19, 82, 5, 3, 14, 1, 2, 1, 3, 0, 4),
  (13, 19, 81, 5, 3, 14, 1, 2, 1, 3, 1, 3),
  (13, 19, 80, 5, 3, 14, 1, 2, 1, 3, 2, 2),
  (13, 19, 79, 5, 3, 14, 1, 2, 1, 3, 3, 1),
  (13, 20, 83, 5, 3, 14, 1, 2, 1, 3, 2, 3),
  (13, 20, 82, 5, 3, 14, 1, 2, 1, 3, 3, 2),
  (13, 20, 81, 5, 3, 14, 1, 2, 1, 3, 4, 1),
  (13, 21, 87, 5, 3, 14, 1, 2, 1, 3, 1, 5),
  (13, 21, 86, 5, 3, 14, 1, 2, 1, 3, 2, 4),
  (13, 21, 85, 5, 3, 14, 1, 2, 1, 3, 3, 3),
  (13, 21, 83, 5, 3, 14, 1, 2, 1, 3, 5, 1),
  (13, 21, 82, 5, 3, 14, 1, 2, 1, 3, 6, 0),
  (13, 22, 90, 5, 3, 14, 1, 2, 1, 3, 1, 6),
  (13, 22, 89, 5, 3, 14, 1, 2, 1, 3, 2, 5),
  (13, 22, 87, 5, 3, 14, 1, 2, 1, 3, 4, 3),
  (13, 22, 86, 5, 3, 14, 1, 2, 1, 3, 5, 2)]

theorem qrWidthRows00_ok : qrWidthRows00.all qrWidthOK2039=true := by decide +kernel


#print axioms qrWidthRows00_ok
end FAHall2039
