import PacketStarPrefix
import PacketStarQuot
import PacketBinLocal

/-!
# One-donor target filled from the normalized prefix and ordinary exterior

Only the last k*e−N cells need exterior labels. These are actual
unprojected decomposable rows; the two owner kernels are not discarded.
-/
namespace RectangularH3.Packet.Star
open Bin

noncomputable section
variable {m k e h b c n N : ℕ} {t : Fin m → ℂ}
variable (E : Fin m ⊕ Fin k ≃ Fin b) (G : Fin h ⊕ Fin e ≃ Fin c)
    (Y : Fin m → Coords k)

theorem slice_axis (q : Fin (k*e)) :
    slice E G Y (tailLabel E (axis q.divNat)) (tailLabel G (axis q.modNat)) = axis q := by
  funext p
  have hi : q=p ↔ q.divNat=p.divNat ∧ q.modNat=p.modNat :=
    finProdFinEquiv.symm.injective.eq_iff.symm.trans Prod.ext_iff
  simp only [slice,project_tail,tailLabel,Equiv.symm_apply_apply,Sum.elim_inr,axis,hi]
  split_ifs <;> simp_all

theorem fill (S : Submodule ℂ (Flat b c))
    (hy : ∀ i w, pair (graph E Y i) w ∈ S)
    (hz : ∀ i v, pair v (axis (G (.inl i))) ∈ S)
    (L : Bin.Layout m n) (M : Markers t)
    (z : Fin m → ℂ) (cols : ℕ → Fin m → ℂ) (hN : N ≤ k*e)
    (hi : Function.Injective (localMatrix L M N e z cols).mulVec)
    (V : Fin n → Fin m → Coords b) (Z : Fin m → Coords c)
    (hV : ∀ j i (p : Fin k), projection E Y (V j i) p = test L M j i (cols p.val))
    (hZ : ∀ i (p : Fin e), Z i (G (.inr p)) = (z i)^p.val)
    (hr : ∀ j i, pair (V j i) (Z i) ∈ S)
    (hext : ∀ q : Fin (k*e), N ≤ q.val →
      pair (tailLabel E (axis q.divNat)) (tailLabel G (axis q.modNat)) ∈ S)
    (v : Coords b) (w : Coords c) : pair v w ∈ S := by
  have hiff := quotient_row E G Y S hy hz
  apply (hiff v w).mpr
  have ht : S.comap (embed E G) = ⊤ := by
    refine extend_prefix hN _ hi _ (fun r => slice E G Y (V r.1 r.2) (Z r.2))
      (fun r => (hiff _ _).mp (hr r.1 r.2)) ?_ ?_
    · intro r q
      rw [slice,hV,hZ]
      rfl
    intro q hq
    rw [← slice_axis E G Y]
    exact (hiff _ _).mp (hext q hq)
  rw [ht]
  exact Submodule.mem_top

end
#print axioms fill
end RectangularH3.Packet.Star
