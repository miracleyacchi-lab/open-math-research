import SplitReceiver1Common168
import SplitSeatAssembly160

namespace RectangularH3.SmallWide.Split168
open Matrix Submodule MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split167
noncomputable section

def r1SeatAxis : R1Seat → Fin 39 :=
  Sum.elim actualSlot r1Slots

theorem r1SeatAxis_bijective : Function.Bijective r1SeatAxis := by decide +kernel
def r1SeatEquiv : R1Seat ≃ Fin 39 := Equiv.ofBijective r1SeatAxis r1SeatAxis_bijective

theorem r1_projected_span
    (W : R1Seat → Matrix (Fin 26) (Fin 26) ℂ)
    (h : ∀ s,Function.Surjective (W s).mulVec) :
    span ℂ (Set.range (fun j : R1Seat × Fin 26 =>
      pair ((W j.1).col j.2) (axis (r1SeatAxis j.1))))=⊤ := by
  apply span_of_fixed_seat_spans _ (fun j : R1Seat × Fin 26 => r1SeatAxis j.1)
  intro s
  let j := r1SeatEquiv.symm s
  have hj : r1SeatAxis j=s := r1SeatEquiv.apply_symm_apply s
  have hspan : span ℂ (Set.range (W j).col)=⊤ := by
    have hjj := h j
    change Function.Surjective ⇑(W j).mulVecLin at hjj
    exact (Matrix.range_mulVecLin (W j)) ▸ LinearMap.range_eq_top.mpr hjj
  apply top_unique
  rw [← hspan]
  apply span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨(j,i),hj⟩,rfl⟩

/-- All 39 seats including the exceptional truncated earlier-tail ticket
merge into the 1014-dimensional projected algebraic space. Actual
tangent-row origins are a separate premise of the receiver certificate. -/
theorem receiver1_projected_full (R : Rec) :
    ∃ (S : S0) (S' : S14) (E : D14) (E' : D13), ∀ den : P,den≠0 →
      ∃ p : RawVar 593 66 → ℂ, eval p den≠0 ∧
        span ℂ (Set.range (fun j : R1Seat × Fin 26 =>
          pair (((receiver1Middle R S S' E E' j.1).map (eval p)).col j.2) (axis (r1SeatAxis j.1))))=⊤ := by
  obtain ⟨S,S',E,E',_,_,h⟩ := receiver1_common_middle R
  refine ⟨S,S',E,E',fun den hd => ?_⟩
  obtain ⟨p,hp,hr⟩ := h den hd
  exact ⟨p,hp,r1_projected_span (fun s => (receiver1Middle R S S' E E' s).map (eval p)) hr⟩

#print axioms receiver1_projected_full
end
end RectangularH3.SmallWide.Split168
