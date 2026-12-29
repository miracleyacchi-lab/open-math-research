import Common961
import Details960
namespace RectangularH3.Upper.Ridge.FC
open Move Link Backwards107 Backwards107.YearEnd CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 165000
set_option exponentiation.threshold 32000000
variable {a b c r l x y e j d u z : ℕ}
open FCCheck

theorem centerStep {w:ℕ} (h:Need a b c) (lo:x≤c) (hi:c≤z)
    (ok:FCCheck.center a b x z w=true) : False := by
  obtain ⟨u,v,m,M,S⟩:=rankBounds h lo hi
  have ha:=h.minA
  have hb:=h.wide
  have hc:=h.low
  have hd:=h.mid
  let p:=rk a b x/a
  let P:=rk a b z/a
  let d:=2*p-b
  let D:=2*P-b
  let m₀:=expected a b c/a
  let f:=2*m₀-b
  let A:=((a-1)*(2*b+(z-(a+b-2))+a-4)+4*a)/a
  let G:=(A+(if w=0 then 0 else D-1))/d
  let t:=(P+1)+G+1+slack a b x z+b+(D+2)
  let V:=rk a b x-t
  unfold FCCheck.center at ok
  dsimp only at ok
  have fact : 4≤d ∧
      (D+2<b-(P+1) ∨ 6*rk a b z+3*a<4*a*b) ∧ b+D+2≤x ∧
      G+4≤d ∧ 2*(D+2)+G≤p+w ∧ a*w<d ∧
      (a-3)*(b-p)+(D+2)≤V ∧
      P+1+(G+1)*(z-b-d)≤V ∧
      D+1+G*(b-p-d-1)+(b-p-1)≤V ∧ t≤rk a b x:=of_decide_eq_true ok
  clear ok
  obtain ⟨hd0,cap,gap,step,space,few,bulk,high,long,okT⟩:=fact
  change p≤m₀ at m
  change m₀≤P at M
  have dn:d≤f:=Nat.sub_le_sub_right (Nat.mul_le_mul_left _ m) _
  have up:f≤D:=Nat.sub_le_sub_right (Nat.mul_le_mul_left _ M) _
  have eq:2*m₀=b+f:=by unfold d p at hd0;unfold f;omega
  have ltA:(a-1)*(2*b+(c-(a+b-2))+a-4)+4*a<a*(A+1):=by
    have top:=(Nat.div_lt_iff_lt_mul (show 0<a by omega)).mp
      (show ((a-1)*(2*b+(z-(a+b-2))+a-4)+4*a)/a<A+1 from Nat.lt_succ_self _)
    rw [Nat.mul_comm (A+1)] at top
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left (a-1) (by omega)) _) top
  have q:(A+(if w=0 then 0 else f-1))/f≤G:=by
    unfold G
    exact (Nat.div_le_div_right (Nat.add_le_add_left (show (if w=0 then 0 else f-1)≤(if w=0 then 0 else D-1) by split <;>omega) A)).trans
      (Nat.div_le_div_left dn (by omega))
  have b₁:=Nat.mul_le_mul_left (a-3) (show b-m₀≤b-p by omega)
  have b₂:=Nat.mul_le_mul_left (G+1) (show c-b-f≤z-b-d by omega)
  have b₃:=Nat.mul_le_mul_left G (show b-m₀-f-1≤b-p-d-1 by omega)
  apply h.bad
  refine V24Central.grid (r:=expected a b c) (t:=c-(a+b-2)) (m:=m₀) (D:=f)
    (sig:=expected a b c*(a+b-2+c)-a*b*c) (A:=A) (S:=slack a b x z)
    (g:=G) (w:=w) (v:=V) rfl ?_
  unfold V24Central.Cert
  unfold L at hc
  refine ⟨ha,by omega,by omega,rfl,eq,rfl,S,ltA,?_,by omega,by omega,by omega,by omega,q,
     by omega,by omega,by omega,?_⟩
  · omega
  unfold V t at *
  omega

theorem directStep (h:Need a b c) (ok:direct a b c=true) : False := by
  have hq:=h.hard
  have ht:=h.top
  have er:rk a b c=expected a b c:=le_antisymm (rankBounds h le_rfl le_rfl).1 (rankBounds h le_rfl le_rfl).2.1
  unfold direct at ok
  dsimp only at ok
  rw [er] at ok
  rcases of_decide_eq_true ok with u|u|u
  · exact hq (.inl u)
  · exact hq (.inr (.inl u))
  exact u ht.symm

theorem spotStep (h:Need a b c) (ok:spot a b c=true) : False := by
  have er:rk a b c=expected a b c:=le_antisymm (rankBounds h le_rfl le_rfl).1 (rankBounds h le_rfl le_rfl).2.1
  unfold spot at ok
  dsimp only at ok
  rw [er] at ok
  exact h.bad (Broad331.anytime (of_decide_eq_true ok))
#print axioms centerStep
#print axioms directStep
#print axioms spotStep
end RectangularH3.Upper.Ridge.FC
