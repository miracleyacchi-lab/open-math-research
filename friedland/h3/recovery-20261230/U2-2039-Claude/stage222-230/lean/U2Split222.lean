import U2Split221
import U2Flex162
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
open Pack77
variable {P Q K l d e x m s : ℕ} {I J:Type}

theorem rank222 (hp:l≤P) (hq:l≤Q) (hd:d+4≤l) (he:e+4≤l) (K:ℕ):
    min (K*l) (P*(d+1)+Q*(e+1))≤J87 P d Q e K l:=by
  have h:=Num120.cover162 hp hd
  have j:=Num120.cover162 hq he
  unfold J87
  rw [if_pos ⟨hp,hq,h,j⟩]
  exact le_max_of_le_right (le_max_right _ _)

theorem bonus222 (hp:m+2≤P) (hq:m+2≤Q) (hd:d+5≤m+2) (he:e+5≤m+2)
    (hs:s≤K):
    min (K*(m+2)) (P*(d+1)+Q*(e+1)+s)≤gain91 P d Q e K (m+2) s 0:=by
  have u:=rank222 hp hq (d:=d) (e:=e) (by omega) (by omega) K
  have v:=rank222 (l:=m+2-1) (P:=P) (Q:=Q) (d:=d) (e:=e)
    (by omega) (by omega) (by omega) (by omega) K
  have w:K*(m+2)=K*(m+2-1)+K:=by rw [show m+2-1=m+1 by omega,Nat.mul_succ K (m+1)]
  unfold gain91 cap91
  split_ifs <;> omega

theorem ample222 [DecidableEq I] [Fintype J] (slots:J→Finset I)
    (hp:m+2≤P) (hq:m+2≤Q) (hd:d+5≤m+2) (he:e+5≤m+2)
    (hs:s≤K) (vol:K*(m+2)≤P*(d+1)+Q*(e+1)+s+Fintype.card J)
    (space:∀j,Fintype.card J+s≤(slots j).card*(m+2)):
    Cond95 P d Q e K m s 0 slots:=by
  intro T
  by_cases zero:T=∅
  · have u:=bonus222 hp hq hd he hs
    have h:used95 slots T=∅:=by simp [zero,used95]
    rw [h,card_empty,Nat.sub_zero,zero,card_empty,Nat.sub_zero,H91]
    omega
  obtain ⟨j,hj⟩:=Finset.nonempty_iff_ne_empty.mpr zero
  have u:(slots j).card≤(used95 slots T).card:=Finset.card_le_card
    (fun i hi=>Finset.mem_biUnion.mpr ⟨j,hj,hi⟩)
  have v:=Nat.mul_le_mul_right (m+2) u
  have w:=space j
  have t:=rank222 hp hq (d:=d) (e:=e) (by omega) (by omega) (K-(used95 slots T).card)
  have f:(K-(used95 slots T).card)*(m+2)≤P*(d+1)+Q*(e+1):=by
    rw [Nat.sub_mul]
    omega
  rw [min_eq_left f] at t
  unfold H91 gain91
  omega

#print axioms ample222
end
end RectangularH3.U2Jan
