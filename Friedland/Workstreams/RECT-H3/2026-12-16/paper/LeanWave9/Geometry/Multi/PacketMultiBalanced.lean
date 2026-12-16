import PacketMultiUniform
import PacketMultiBudget
import PacketStarArithmetic

/-!
# The full cyclic star criterion at the official ceiling
-/
namespace RectangularH3.Packet.Multi

variable {a b c m k d e n r : ℕ}

theorem balanced (ha : d+2≤a) (hr : r=a*m) (hb : b=m+k) (hc : c=m+d*m+e)
    (hm : 0<m) (hk : 0<k) (he : 0<e) (hn : 0<n) (hd : 1≤d)
    (hfull : d*(k-1)+n=m) (hs : e≤m ∨ n≤k) (hbudget : k*c≤m*(a+b-2)) :
    GridSpan a b c r := by
  obtain ⟨hcap,hroom⟩ := room ha hr hb hc hk hn hd hfull hbudget
  exact uniform ha hr hb hc hm hk he hn hcap hfull.le hs hroom

theorem balanced_expected (ha : d+2≤a) (hr : expected a b c=a*m)
    (hb : b=m+k) (hc : c=m+d*m+e) (hm : 0<m) (hk : 0<k) (he : 0<e)
    (hn : 0<n) (hd : 1≤d) (hfull : d*(k-1)+n=m) (hs : e≤m ∨ n≤k) :
    GridSpan a b c (expected a b c) :=
  balanced ha hr hb hc hm hk he hn hd hfull hs (Star.exact_budget (by omega) hr hb rfl)

#print axioms balanced_expected
end RectangularH3.Packet.Multi
