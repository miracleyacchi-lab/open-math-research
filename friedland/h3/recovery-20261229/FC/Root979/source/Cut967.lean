import Upper957
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 135000
variable {l e c r w j u p B lo hi:ℕ}
local notation "X" => Mini.Exact.left

def except216 (l e c r j:ℕ) : Bool :=
  (List.range (l-2*j)).all fun i=>
    let w:=2*j+i
    decide (w=216) || Mini.Exact.localTest e c r w ((j+1)*(l-w))
      (Mini.Exact.left l e c r w) (Mini.Exact.right l e w)

theorem cut967 (hl:0<l) (ct:l<c) (hw:2*j≤w) (wl:w<l) (wp:w≤p) (pe:p≤e)
    (s49:1+r*w-c*p+(p-w)*(l-w)≤w*(e-p))
    (s50:1+r*w-c*p+(j+1)*(l-w)*(p-w)≤p*(e-p))
    (ok:except216 l e c r j=true) : w=216 ∧ X l e c r w≤p ∧ p≤Mini.Exact.right l e w := by
  unfold except216 at ok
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
  rw [Bool.or_eq_true,decide_eq_true_eq] at t
  rcases t with t|t
  · exact ⟨t,dn,up⟩
  exfalso
  exact (not_lt_of_ge s50) (point868 (by omega) wp pe t dn up)

theorem only967 {w p:ℕ} (hw:18≤w) (wl:w<218) (wp:w≤p) (pe:p≤1745)
    (s49:1+3466*w-433*p+(p-w)*(218-w)≤w*(1745-p))
    (s50:1+3466*w-433*p+10*(218-w)*(p-w)≤p*(1745-p)) : w=216 ∧ p=1727 := by
  obtain ⟨rfl,lo,hi⟩:=cut967 (l:=218) (e:=1745) (c:=433) (r:=3466) (j:=9) (by decide) (by decide) hw wl wp pe s49 s50 (by decide +kernel)
  have l:1727≤p:=lo
  have u:p≤1730:=hi
  refine ⟨rfl,?_⟩
  interval_cases p
  · rfl
  all_goals exfalso;revert s50;decide +kernel
#print axioms only967
end RectangularH3.Upper.Ridge.Fine
