import SplitR2Reindex172
import SplitSeatAssembly160

namespace RectangularH3.SmallWide.Split171
open Matrix Submodule RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split169
noncomputable section

abbrev R2Seat := Fin 27 ⊕ Fin 12

/-- Assemble all ordered seat matrices into the entire receiver-2
quotient. Individual seat ranks must be at the same raw tuple. -/
theorem r2_projected_full
    (W : R2Seat → Matrix (Fin 27) (Fin 27) ℂ)
    (h : ∀ s,Function.Surjective (W s).mulVec) :
    span ℂ (Set.range (fun j : R2Seat × Fin 27 =>
      pair ((W j.1).col j.2) (axis (r2SlotsEquiv j.1))))=⊤ := by
  apply span_of_fixed_seat_spans _ (fun j : R2Seat × Fin 27 => r2SlotsEquiv j.1)
  intro s
  let i := r2SlotsEquiv.symm s
  have hi : r2SlotsEquiv i=s := r2SlotsEquiv.apply_symm_apply s
  have hs : span ℂ (Set.range (W i).col)=⊤ := by
    have h' := h i
    change Function.Surjective ⇑(W i).mulVecLin at h'
    exact (Matrix.range_mulVecLin (W i)) ▸ LinearMap.range_eq_top.mpr h'
  apply top_unique
  rw [← hs]
  apply span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨⟨(i,j),hi⟩,rfl⟩

#print axioms r2_projected_full
end
end RectangularH3.SmallWide.Split171
