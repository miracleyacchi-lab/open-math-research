import Exact866
import Root865
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 135000
variable {l e c r w j u p B lo hi:ℕ}
local notation "X" => Mini.Exact.left

theorem point868 (ct:0<c) (wp:w≤p) (pe:p≤e)
    (ok:Mini.Exact.localTest e c r w B lo hi=true) (lp:lo≤p) (ph:p≤hi) :
    p*(e-p)<1+r*w-c*p+B*(p-w) := by
  have t:bounded e c r w B lo hi:=by
    simp only [Mini.Exact.localTest,bounded,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      ←not_le,imp_iff_not_or] at ok ⊢
    exact ok
  exact bounded_sound ct wp pe t lp ph

theorem large868 (hl:0<l) (ct:l<c) (hw:2*j≤w) (wl:w<l) (wp:w≤p) (pe:p≤e)
    (s49:1+r*w-c*p+(p-w)*(l-w)≤w*(e-p))
    (s50:1+r*w-c*p+(j+1)*(l-w)*(p-w)≤p*(e-p))
    (ok:Mini.Exact.large l e c r j=true) : False := by
  unfold Mini.Exact.large at ok
  have t:=List.all_eq_true.mp ok (w-2*j) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hw] at t
  have h:1+r*w-c*p+l*p≤l*w+w*(e-w):=by
    zify [wp,pe,show w≤l by omega,wp.trans pe] at s49 ⊢
    linarith only [s49]
  have up:p≤Mini.Exact.right l e w:=by
    unfold Mini.Exact.right
    have z:p-w≤w*(e-w)/l:=by
      apply (Nat.le_div_iff_mul_le hl).mpr
      rw [Nat.sub_mul,mul_comm p l,mul_comm w l]
      omega
    omega
  have dn:X l e c r w≤p:=by
    unfold Mini.Exact.left
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega:0<c-l)).mpr
    rw [Nat.succ_mul,Nat.mul_sub p c l,mul_comm p c,mul_comm p l]
    omega
  exact (not_lt_of_ge s50) (point868 (by omega) wp pe t dn up)

theorem small868 (ct:0<c) (hw:w<2*j) (wp:w≤p) (pe:p≤e)
    (thin:0<w → 3≤w ∧ p≤w+u*(w-2))
    (best:1+r*w-c*p+charge705 l j w*(p-w)≤p*(e-p))
    (ok:Mini.Exact.small l e c r j u=true) : False := by
  unfold Mini.Exact.small at ok
  have t:=List.all_eq_true.mp ok w (List.mem_range.mpr hw)
  rw [Bool.or_eq_true,decide_eq_true_eq] at t
  rcases t with h|h
  · have :=thin (by omega);omega
  have up:p≤(if w=0 then e else min e (w+u*(w-2))):=by
    split
    · exact pe
    exact le_min pe (thin (by omega)).2
  exact (not_lt_of_ge best) (point868 ct wp pe h wp up)
#print axioms large868
#print axioms small868
end RectangularH3.Upper.Ridge.Fine
