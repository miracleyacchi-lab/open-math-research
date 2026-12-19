import CoreFanCapacity197
import CoreFanActualRoster235
import CoreFanReserveSlots192

/-! Exact reserve slots for the h=q branch. Only six minimal shape
checks are finite; all larger a,b use the proved monotonicity. -/
namespace RectangularH3.FortyEight.SmallWide

def fanReserveShape268 (r : Fin 6) : ReserveParams197 :=
  ⟨fanHeight230 r+2,fanHeight230 r,fanFirst230 r,
   max 9 (3*fanHeight230 r-2),if r.val=4 then 850 else 600⟩

theorem fan_reserve_endpoint268 : ∀ r : Fin 6, reserveEndpoint197 (fanReserveShape268 r) := by
  unfold reserveEndpoint197
  decide +kernel

theorem fan_wide_cut268 {q b : ℕ} (hq : q≤8)
    (h : (fanChooseRow235 q b).val=4) : 850≤b := by
  unfold fanChooseRow235 at h
  split_ifs at h with heq hb
  · norm_num at h
  · omega
  · change (q-4)%6=4 at h
    have hh : q-4<6 := by omega
    rw [Nat.mod_eq_of_lt hh] at h
    omega

theorem fan_reserve_actual268 {a b q : ℕ} (ha : 9≤a) (hb : 600≤b)
    (hq₁ : 4≤q) (hq₂ : q≤8) (hqA : 3*q-2≤a) :
    let r := fanChooseRow235 q b
    let k := fanHeight230 r+2
    let p := fanFirst230 r
    let T := (b-k)/fanHeight230 r
    k≤T ∧ T*fanHeight230 r≤b-k ∧ p<a ∧
    ∀ mark : Fin k ↪ Fin p, Nonempty (ReserveCell192 mark ↪ Fin (a-p) × Fin (T-k)) := by
  let r := fanChooseRow235 q b
  let P := fanReserveShape268 r
  have hP : P.a₀ ≤ a := by
    change max 9 (3*fanHeight230 r-2) ≤ a
    rw [fan_row_height235 hq₁ hq₂]
    exact max_le ha hqA
  have hB : P.b₀ ≤ b := by
    change (if r.val=4 then 850 else 600) ≤ b
    split_ifs with hr
    · exact fan_wide_cut268 hq₂ hr
    · exact hb
  obtain ⟨hp,hT,hCap,hCore⟩ := reserveCapacity_mono197 P (fan_reserve_endpoint268 r) hP hB
  refine ⟨hT,hCore,hp,fun mark => ?_⟩
  have hp0 : 0<fanFirst230 r :=
    (show ∀ r : Fin 6, 0<fanFirst230 r by decide +kernel) r
  have he : fanFirst230 r + (a-fanFirst230 r) - 1 = a-1 := by
    have h : fanFirst230 r<a := hp
    omega
  refine ⟨reserveExtras192 mark hT hp0 ?_⟩
  rw [he]
  exact hCap

#print axioms fan_reserve_actual268
end RectangularH3.FortyEight.SmallWide
