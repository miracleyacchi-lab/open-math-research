import PacketStarArithmetic
import PacketStarGlue
import PacketStarCycle
import PacketBinCount
import PacketBinPlace

/-!
# One full and one partial cyclic route, no residual rank assumptions

For b=m+k, c=2m+e with k,e positive and at most m, all rows
use exactly a*m labels. No table, parity test, or integrality residue
condition other than the uniform count is used.
-/
namespace RectangularH3.Packet.Star
open Bin

variable {a b c m k e n r : ℕ}

theorem uniform (ha : 3≤a) (hr : r=a*m) (hb : b=m+k) (hc : c=m+m+e)
    (hk : 0<k) (hkm : k≤m) (he : 0<e) (hem : e≤m)
    (hn : 0<n) (hcap : k+(n-1)≤m) (hbudget : k*e+(m+m+m)≤n*m+r) :
    GridSpan a b c r := by
  let N := min (n*m) (k*e)
  have hN : N≤k*e := min_le_right _ _
  have hh : m+m+m ≤ r := by
    have := Nat.mul_le_mul_right m ha
    omega
  have hR : m+m+m+(k*e-N)≤r := by unfold N; omega
  obtain ⟨d,hd,hdn,hlo,hhi⟩ := trim (he.trans_le hem) he hk hn
  obtain ⟨w,hw,hws,hfit⟩ := widths he hd hlo
  obtain ⟨L,_,hl⟩ := Bin.pack ⟨0,hd⟩ w hw (show ∑ j, w j ≤ m by omega)
  have hw' : fits L N e := by
    intro j q hq
    rw [hl]
    exact hfit j _ (q.isLt.trans_le hN) hq
  obtain ⟨t,z,M,Y,ht,_,hi⟩ := lift_local L he hem hhi hw'
  let ρ : Fin a × Fin m ≃ Fin r := finProdFinEquiv.trans (finCongr hr.symm)
  let E : Fin m ⊕ Fin k ≃ Fin b := finSumFinEquiv.trans (finCongr hb.symm)
  let C : Fin (m+m) ⊕ Fin e ≃ Fin c := finSumFinEquiv.trans (finCongr hc.symm)
  obtain ⟨x,f,s,V,hA⟩ := cycle_common ρ t L.u
  apply glue L x f s V (cycle ρ) hA ht (cycle_inj ρ ha) (by omega)
  intro g
  exact specialize _ (cycle_inj ρ ha g) E C L M z Y hk (by omega) hN hR hi

theorem uniform_budget (ha : 3≤a) (hr : r=a*m) (hb : b=m+k) (hc : c=m+m+e)
    (hk : 0<k) (hkm : k≤m) (he : 0<e) (hem : e≤m)
    (hbudget : k*c≤m*(a+b-2)) : GridSpan a b c r := by
  exact uniform (n:=m-k+1) ha hr hb hc hk hkm he hem (by omega) (by omega)
    (transfer_budget ha hr hb hc hkm hbudget)

theorem uniform_expected (ha : 3≤a) (hr : expected a b c = a*m) (hb : b=m+k)
    (hc : c=m+m+e) (hk : 0<k) (hkm : k≤m) (he : 0<e) (hem : e≤m) :
    GridSpan a b c (expected a b c) :=
  uniform_budget ha hr hb hc hk hkm he hem (exact_budget ha hr hb rfl)

#print axioms uniform_expected
end RectangularH3.Packet.Star
