import PacketMultiCycle
import PacketMultiSpecialize

/-!
# All cyclic routes with any number of full receivers

There are no remaining geometric hypotheses. At each candidate slot
count the exterior budget is a single natural inequality. The result is
the literal bounded-grid tangent target.
-/
namespace RectangularH3.Packet.Multi

theorem uniform {a b c m k d e n r : ℕ} (ha : d+2≤a) (hr : r=a*m)
    (hb : b=m+k) (hc : c=m+d*m+e) (hm : 0<m) (hk : 0<k) (he : 0<e) (hn : 0<n)
    (hcap : k+(n-1)≤m) (hfull : d*(k-1)+n≤m) (hs : e≤m ∨ n≤k)
    (hroom : m+d*m+m+(k*e-min (n*m) (k*e))≤r) : GridSpan a b c r := by
  obtain ⟨P⟩ := profile hm hk he hn hcap hs
  let ρ : Fin a × Fin m ≃ Fin r := finProdFinEquiv.trans (finCongr hr.symm)
  let E : Fin m ⊕ Fin k ≃ Fin b := finSumFinEquiv.trans (finCongr hb.symm)
  let C : Fin (m+d*m) ⊕ Fin e ≃ Fin c := finSumFinEquiv.trans (finCongr hc.symm)
  obtain ⟨x,f,s,V,hA⟩ := common ha ρ P.t P.L.u
  apply global_glue P.L (groups ha ρ) (dirs ha) x f s V P.inj hA (covers ha ρ)
  exact fun g => local_open _ (groups_inj ha ρ g) E C P hk hfull hroom

#print axioms uniform
end RectangularH3.Packet.Multi
