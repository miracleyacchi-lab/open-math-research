import GeneralS1ShortGrid1015
import SmallDeficitCanonical0225
namespace RectangularH3.Backwards107

/-- A new short-width cut: the true rank and available period count
are explicit, so no unsupported rounding or extra width is introduced. -/
def generalFirstExcessShortHit1015 : Scope := fun a b c =>
 5≤a ∧ b≤(a-1)*(a-1) ∧ deficit a b c=L a b+1 ∧
 c≤expected a b c ∧ expected a b c≤(expected a b c-c)*(b+3)

theorem grid_general_first_excess_short1015 {a b c : ℕ} (hs : Strict a b c)
 (ha : 5≤a) (he : deficit a b c=L a b+1) (hc : c≤expected a b c)
 (hcap : expected a b c≤(expected a b c-c)*(b+3)) : GridSpan a b c (expected a b c) := by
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
 have hr : r=q*(b-1) := by
   have h := Nat.mul_add q (b-1) 1
   rw [show b-1+1=b by omega,Nat.mul_one] at h
   omega
 have hn : 4≤b-1 := by omega
 have hk : r-c≤q*(b-1) := by omega
 have hcap' : q*(b-1)≤(r-c)*((b-1)+4) := by
   rw [←hr,show b-1+4=b+3 by omega]
   exact hcap
 have hg := RectangularH3.GeneralS1.grid_general_first_excess_capacity1015 (q:=q) (n:=b-1) (k:=r-c) hq hn hk hcap'
 rw [hqa,show b-1+1=b by omega,←hr,show r-(r-c)=c by omega] at hg
 exact hg

theorem valid_general_first_excess_short1015 : Valid generalFirstExcessShortHit1015 := by
 rintro a b c hs ⟨ha,_,he,hc,hcap⟩
 exact grid_general_first_excess_short1015 hs ha he hc hcap
#print axioms grid_general_first_excess_short1015
#print axioms valid_general_first_excess_short1015
end RectangularH3.Backwards107
