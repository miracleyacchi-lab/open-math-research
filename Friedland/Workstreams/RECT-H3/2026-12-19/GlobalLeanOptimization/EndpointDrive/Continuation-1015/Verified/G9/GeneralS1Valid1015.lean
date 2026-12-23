import GeneralS1Grid1015
import SmallDeficitCanonical0225
namespace RectangularH3.Backwards107

def generalFirstExcessHit1015 : Scope := fun a b c =>
 6≤a ∧ (a-1)*(a-1)<b ∧ deficit a b c=L a b+1

theorem grid_general_first_excess1015 {a b c : ℕ} (hs : Strict a b c)
 (ha : 4≤a) (hb : (a-1)*(a-1)<b) (he : deficit a b c=L a b+1) :
 GridSpan a b c (expected a b c) := by
 let q:=a-1
 let r:=expected a b c
 let e:=deficit a b c
 have hqa : q+1=a := by dsimp [q];omega
 have hq : 3≤q := by omega
 have hL : L a b=b+q-1 := by unfold L;omega
 have hE : e=b+q := by dsimp [e];rw [he,hL];omega
 have hrange := strict_rank_range0143 hs
 have hRE : r+e=a*b := by
   dsimp [r,e,deficit]
   have h:=hrange.2
   omega
 have hR : r+q=q*b := by
   rw [←hqa] at hRE
   rw [hE,Nat.add_mul,one_mul] at hRE
   omega
 have hb' := hs.ordered₁
 have hb2 : 2≤b := by omega
 have hr : r=q*(b-1) := by
   have h := Nat.mul_add q (b-1) 1
   rw [show b-1+1=b by omega,Nat.mul_one] at h
   omega
 have hprod : r*L a b=q*(q+1)+(q*(b-2))*e := by
   rw [hL,hE,hr]
   have hLsum : b+q-1=(b-1)+q := by omega
   rw [hLsum]
   apply Int.ofNat_inj.mp
   push_cast [Nat.cast_sub (by omega : 1≤b), Nat.cast_sub hb2]
   ring
 have hh : q*(q+1)<e := by
   rw [hE,Nat.mul_succ]
   change q*q<b at hb
   omega
 have hfloor : r*L a b/e=q*(b-2) := by
   have hp : 0<e := by omega
   have hz : q*(q+1)/e=0 := Nat.div_eq_of_lt hh
   rw [hprod,Nat.add_mul_div_right _ _ hp,hz]
   omega
 have hupper : q*(b-2)≤Upper a b-1 := by
   unfold Upper
   have hA : a-1=q := rfl
   rw [hA]
   have h := Nat.mul_add q (b-2) 1
   rw [show b-2+1=b-1 by omega,Nat.mul_one] at h
   omega
 have htop : smallRankHigh0225 a b r=q*(b-2) := by
   unfold smallRankHigh0225
   change min (Upper a b-1) (r*L a b/e)=q*(b-2)
   rw [hfloor,min_eq_right hupper]
 apply grid_from_rank_top_under_cuts0225 rank_step_recovery_full0225 hs hrange.1 hrange.2 rfl
 intro _ _
 have hg := RectangularH3.GeneralS1.grid_general_first_excess_family1015 (q:=q) (n:=b-1) hq (by omega)
 have hcr : q*(b-1)-q=q*(b-2) := by
   have h:=Nat.mul_add q (b-2) 1
   rw [show b-2+1=b-1 by omega,Nat.mul_one] at h
   omega
 rw [hqa,show b-1+1=b by omega,hcr,←hr] at hg
 rwa [htop]

theorem valid_general_first_excess1015 : Valid generalFirstExcessHit1015 := by
 rintro a b c hs ⟨ha,hb,he⟩
 exact grid_general_first_excess1015 hs (by omega) hb he
#print axioms grid_general_first_excess1015
#print axioms valid_general_first_excess1015
end RectangularH3.Backwards107
