import V24Coverage1142
import Peak716
namespace RectangularH3.Upper.Ridge.WideV24
open Move Link Backwards107 CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 110000
variable {a b c r w p j l e B u v : ℕ}

def cut (e c r w B u v:ℕ) : Bool:=
  let q:=r*w/c
  let x:=AppendixV.Table.vertex (e+c) B u (min q v)
  let y:=AppendixV.Table.vertex e B (max u (q+1)) v
  decide ((u≤min q v → (e+c)*x+B*w<1+r*w+x*x+B*x) ∧
       (max u (q+1)≤v → e*y+B*w<y*y+B*y))

theorem checked (hc:0<c) (wp:w≤p) (pe:p≤e) (ok:cut e c r w B u v=true)
    (low:u≤p) (high:p≤v) : p*(e-p)<1+r*w-c*p+B*(p-w):=by
  unfold cut at ok
  dsimp only at ok
  have a:=of_decide_eq_true ok
  have b:bounded e c r w B u v:=a
  exact bounded_sound hc wp pe b low high

def large (l e c r j w:ℕ):Bool :=
  let P:=w*(e+l-w)
  cut e c r w ((j+1)*(l-w)) (max w ((1+r*w-P+(c-l-1))/(c-l))) (min e (P/l))

theorem window (pos:0<l) (lc:l<c) (wl:w≤l) (wp:w≤p) (pe:p≤e)
    (s49:1+r*w-c*p+(p-w)*(l-w)≤w*(e-p)) :
    let P:=w*(e+l-w)
    max w ((1+r*w-P+(c-l-1))/(c-l))≤p ∧ p≤min e (P/l) := by
  let P:=w*(e+l-w)
  have h:1+r*w-c*p+p*l≤P:=by
    unfold P
    rw [show e+l-w=e+(l-w) by omega,Nat.mul_add]
    have f:p*l=(p-w)*(l-w)+w*(l-w)+w*p:=by
      calc p*l = p*(l-w)+p*w := by rw [←Nat.mul_add,Nat.sub_add_cancel wl]
           _ = _ := by rw [←Nat.add_mul,Nat.sub_add_cancel wp,Nat.mul_comm p w]
    rw [f]
    have t:=Nat.mul_sub w e p
    have k:=Nat.mul_le_mul_left w pe
    omega
  have t:(c-l)*p=c*p-p*l:=by rw [Nat.sub_mul,Nat.mul_comm l]
  have q:1+r*w-P≤p*(c-l):=by rw [Nat.mul_comm p,t];omega
  refine ⟨max_le wp ?_, le_min pe ((Nat.le_div_iff_mul_le pos).mpr (by omega))⟩
  rw [←Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega:0<c-l),Nat.succ_mul]
  omega

theorem exclude (hl:0<l) (lc:l<c) (wl:w≤l) (wp:w≤p) (pe:p≤e)
    (s49:1+r*w-c*p+(p-w)*(l-w)≤w*(e-p))
    (s50:1+r*w-c*p+(j+1)*(l-w)*(p-w)≤p*(e-p))
    (ok:large l e c r j w=true) : False := by
  obtain ⟨lo,hi⟩:=window hl lc wl wp pe s49
  exact (not_lt_of_ge s50) (checked (by omega:0<c) wp pe ok lo hi)
#print axioms window
#print axioms exclude
end RectangularH3.Upper.Ridge.WideV24
