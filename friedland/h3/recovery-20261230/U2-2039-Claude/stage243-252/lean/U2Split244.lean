import U2Split243
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
open Pack77
namespace Tight
variable {P Q K l d e x m s : ℕ} {I J:Type}

theorem cost (hp:3*l≤P) (hd:d+2≤l):P*(d+1)≤(P-3)*l:=by
  have x:=Nat.mul_le_mul_left P hd
  rw [Nat.mul_succ P (d+1)] at x
  rw [Nat.sub_mul]
  omega

theorem rank244 (hp:3*l≤P) (hq:3*l≤Q) (hd:d+2≤l) (he:e+2≤l) (K:ℕ):
    min (K*l) (P*(d+1)+Q*(e+1))≤J87 P d Q e K l:=by
  have h:=cost hp hd
  have j:=cost hq he
  unfold J87
  rw [if_pos ⟨by omega,by omega,h,j⟩]
  exact le_max_of_le_right (le_max_right _ _)

theorem bonus244 (hp:3*(m+2)≤P) (hq:3*(m+2)≤Q) (hd:d+2≤m+2) (he:e+2≤m+2)
    (hs:s+6*(m+2)≤K):
    min (K*(m+2)) (P*(d+1)+Q*(e+1)+s)≤gain91 P d Q e K (m+2) s 0:=by
  have u:=rank244 hp hq (d:=d) (e:=e) (by omega) (by omega) K
  have v:=lower (l:=m+2-1) (P:=P) (Q:=Q) (d:=d) (e:=e)
    (by omega) (by omega) (by omega) (by omega) K
  have w:K*(m+2)=K*(m+2-1)+K:=by rw [show m+2-1=m+1 by omega,Nat.mul_succ K (m+1)]
  unfold gain91 cap91
  split_ifs <;> omega

theorem ample244 [DecidableEq I] [Fintype J] (slots:J→Finset I)
    (hp:3*(m+2)≤P) (hq:3*(m+2)≤Q) (hd:d+2≤m+2) (he:e+2≤m+2)
    (hs:s+6*(m+2)≤K) (vol:K*(m+2)≤P*(d+1)+Q*(e+1)+s+Fintype.card J)
    (space:∀j,Fintype.card J+s≤(slots j).card*(m+2)):
    Cond95 P d Q e K m s 0 slots:=by
  intro T
  by_cases zero:T=∅
  · have u:=bonus244 hp hq hd he hs
    have h:used95 slots T=∅:=by simp [zero,used95]
    rw [h,card_empty,Nat.sub_zero,zero,card_empty,Nat.sub_zero,H91]
    omega
  obtain ⟨j,hj⟩:=Finset.nonempty_iff_ne_empty.mpr zero
  have u:(slots j).card≤(used95 slots T).card:=Finset.card_le_card
    (fun i hi=>Finset.mem_biUnion.mpr ⟨j,hj,hi⟩)
  have v:=Nat.mul_le_mul_right (m+2) u
  have w:=space j
  have t:=rank244 hp hq (d:=d) (e:=e) (by omega) (by omega) (K-(used95 slots T).card)
  have f:(K-(used95 slots T).card)*(m+2)≤P*(d+1)+Q*(e+1):=by
    rw [Nat.sub_mul]
    omega
  rw [min_eq_left f] at t
  unfold H91 gain91
  omega

#print axioms ample244
end Tight
end
end RectangularH3.U2Jan
