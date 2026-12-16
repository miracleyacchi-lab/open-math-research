import PacketBinCount
import PacketBinPlace
import PacketBinLocal

/-!
# The normalized one-partial-donor theorem, all budgets

No restriction on m modulo e. With k+n−1 ≤ m and 0 < e ≤ m, at most
n−1 independent zero-sum kernel rows plus the ordinary row attain rank
min(nm,ke). The markers and Y are common to all evaluations. The columns
are actual pairs of a middle coordinate q/e and third coordinate q%e.

This is not by itself a tangent-spanning theorem: installation inside raw
full-target quotient maps and simultaneous donor chart gluing are separate.
-/
namespace RectangularH3.Packet.Bin
open Matrix Module

variable {m n k e : ℕ}

theorem markers_good {t : Fin m → ℂ} (L : Layout m n) (M : Markers t) :
    LinearIndependent ℂ (fun j : {j // j≠L.ord} => moments t M.weights (L.A j.val)) ∧
    ∀ j, j≠L.ord → ∑ i, moments t M.weights (L.A j) i = 0 := by
  constructor
  · exact (Matrix.linearIndependent_rows_iff_isUnit.mpr M.unit).comp
      (fun j : {j // j≠L.ord} => L.A j.val)
      (L.inject.comp Subtype.val_injective)
  intro j hj
  apply M.kernel
  have := L.pos L.ord
  have := L.pos j
  have := L.size j hj
  have := L.first j hj
  omega

theorem normalized_rank (he : 0<e) (hle : e≤m) (hk : 0<k) (hn : 0<n)
    (hcap : k+(n-1) ≤ m) :
    ∃ b, 0<b ∧ b≤n ∧ ∃ (L : Layout m b) (t z : Fin m → ℂ) (M : Markers t)
        (Y : ℕ → Fin m → ℂ), Function.Injective t ∧ (∀ i, t i ≠ 0) ∧
      LinearIndependent ℂ (fun j : {j // j≠L.ord} => moments t M.weights (L.A j.val)) ∧
      (∀ j, j≠L.ord → ∑ i, moments t M.weights (L.A j) i = 0) ∧
      finrank ℂ (LinearMap.range (localMatrix L M (k*e) e z Y).mulVecLin) =
        min (n*m) (k*e) := by
  obtain ⟨b,hb,hbn,hlo,hhi⟩ := trim (he.trans_le hle) he hk hn
  obtain ⟨w,hw,hws,hfit⟩ := widths he hb hlo
  obtain ⟨L,_,hl⟩ := pack ⟨0,hb⟩ w hw (show ∑ j, w j ≤ m by omega)
  let N := min (n*m) (k*e)
  have hN : N ≤ k*e := min_le_right _ _
  have hw' : fits L N e := by
    intro j q hh
    rw [hl]
    exact hfit j _ (q.isLt.trans_le hN) hh
  obtain ⟨t,z,M,Y,ht,ht',hi⟩ := lift_local L he hle hhi hw'
  obtain ⟨hind,hker⟩ := markers_good L M
  refine ⟨b,hb,hbn,L,t,z,M,Y,ht,ht',hind,hker,le_antisymm (le_min ?_ ?_) ?_⟩
  · refine le_trans ?_ (Nat.mul_le_mul_right m hbn)
    simpa only [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin] using
      (LinearMap.range (localMatrix L M (k*e) e z Y).mulVecLin).finrank_le
  · simpa only [Module.finrank_pi,Fintype.card_fin] using
      (localMatrix L M (k*e) e z Y).mulVecLin.finrank_range_le
  have hx : finrank ℂ (LinearMap.range (localMatrix L M N e z Y).mulVecLin) = N := by
    change Function.Injective (localMatrix L M N e z Y).mulVecLin at hi
    rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi,Fintype.card_fin]
  refine hx.ge.trans (Submodule.finrank_mono ?_)
  rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨Fin.castLE hN i,rfl⟩

#print axioms normalized_rank
end RectangularH3.Packet.Bin
