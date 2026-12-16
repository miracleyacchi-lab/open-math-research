import A4ManyRank
import A4ManyTransfer
import A4ManyParity

/-! The number of masks and the gap c−b are unbounded. General row
tests are intersected on one common chart before transport to integer data. -/
namespace RectangularH3.OneSided.Many
noncomputable section

theorem many_slices (m n : ℕ) (hm : 0<m) (hn : 0<n) (h : m ≤ 2*n) :
    GridSpan 4 ((m+2)*n) ((m+2)*n+m+2) (2*((m+2)*n)+m) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let P := Lot m n
  let recv : Bucket m → Fin n → P := Prod.mk
  let mark : Labels P m → Bucket m := Sum.elim Prod.fst Sum.inr
  let se := Fintype.equivFin (Option P)
  let s (j : Option P) : ℂ := (se j).val
  have hs : Function.Injective s := fun _ _ e => se.injective (Fin.ext (Nat.cast_injective e))
  let lam : P → ℂ := s ∘ some
  have hl : Function.Injective lam := hs.comp (Option.some_injective P)
  have hb : Fintype.card P = (m+2)*n := by
    simp only [P,Lot,Bucket,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,add_comm 2 m]
  have hwidth : 2 ≤ Fintype.card P := by rw [hb];nlinarith
  obtain ⟨color,hc,hw⟩ := h_any_parity hwidth s hs
  refine grid_of_blocks hm hb group recv mark (fun _ _ => rfl) color hc s hs lam hl ?_ hw
  intro k
  exact receiver_open h k s hs lam hl

theorem long_gap (b m : ℕ) (hb : 4≤b) (hm : 0<m)
    (hd : m+2 ∣ b) (h : m*(m+4)<2*b+m+4) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  rw [(long_rank_iff b m hb).mpr h]
  obtain ⟨n,rfl⟩ := hd
  have hn : 0<n := Nat.pos_of_ne_zero (fun hn => by rw [hn,mul_zero] at hb;omega)
  exact many_slices m n hm hn (room hn h)

#print axioms many_slices
#print axioms long_gap
end
end RectangularH3.OneSided.Many
