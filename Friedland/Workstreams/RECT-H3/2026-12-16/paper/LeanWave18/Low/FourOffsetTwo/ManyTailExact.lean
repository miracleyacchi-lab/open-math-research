import ManySlotsEnd
import ManyTailPair
import A4ManyExact

/-! The two surplus middle coordinates are covered at each slot using
two ordinary labels and all m dependent labels. This gives the offset 2
class at every positive gap, at its actual critical rank. -/
namespace RectangularH3.OneSided.Many.Offset
noncomputable section

theorem slices (m n : ℕ) (hm : 0<m) (hn : 0<n) (h : m ≤ 2*n) :
    GridSpan 4 ((m+2)*n+2) ((m+2)*n+2+m+2) (2*((m+2)*n+2)+m) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let P := Wide m n
  let se := Fintype.equivFin (Option P)
  let s (j : Option P) : ℂ := (se j).val
  have hs : Function.Injective s := fun _ _ e => se.injective (Fin.ext (Nat.cast_injective e))
  let lam : P → ℂ := s ∘ some
  have hl : Function.Injective lam := hs.comp (Option.some_injective P)
  have hb : Fintype.card P = (m+2)*n+2 := by
    simp only [P,Wide,Lot,Bucket,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,add_comm 2 m]
  have hwidth : 2 ≤ Fintype.card P := by rw [hb];omega
  obtain ⟨color,hc,hw⟩ := h_any_parity hwidth s hs
  refine grid_of_slots hm hb wideGroup assignment ?_ color hc s hs lam hl ?_ hw
  · intro k
    exact ⟨.inl (.inl (k,⟨0,hn⟩)),rfl⟩
  · intro k
    exact slot_open _ _ _ _ _ ⟨extParam h k,slot_clear h k s hs lam hl⟩

theorem room_two {m n : ℕ} (hn : 0<n) (h : m*(m+4)<2*((m+2)*n+2)+m+4) :
    m ≤ 2*n := by
  by_contra! hh
  have he : 2*n+1 ≤ m := hh
  have hu := Nat.mul_le_mul_right (m+2) he
  nlinarith

theorem long_gap_offset_two (b m : ℕ) (hb : 4 ≤ b) (hm : 0<m)
    (hd : m+2 ∣ b-2) (h : m*(m+4)<2*b+m+4) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  rw [(long_rank_iff b m hb).mpr h]
  obtain ⟨n,hn⟩ := hd
  have hpos : 0<n := by
    by_contra! hu
    rw [show n=0 from by omega, mul_zero] at hn
    omega
  have he : b=(m+2)*n+2 := by omega
  rw [he] at h ⊢
  exact slices m n hm hpos (room_two hpos h)

theorem third_gap_two (b : ℕ) (hb : 8 ≤ b) (hd : b % 5 = 2) :
    GridSpan 4 b (b+5) (expected 4 b (b+5)) := by
  change GridSpan 4 b (b+3+2) (expected 4 b (b+3+2))
  apply long_gap_offset_two b 3 (by omega) (by decide)
  · omega
  · omega

#print axioms slices
#print axioms long_gap_offset_two
#print axioms third_gap_two
end
end RectangularH3.OneSided.Many.Offset
