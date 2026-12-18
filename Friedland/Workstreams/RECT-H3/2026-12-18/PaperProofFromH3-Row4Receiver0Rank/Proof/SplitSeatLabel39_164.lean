import SplitPilotUnit0_162
import SplitSeatAssembly160

namespace RectangularH3.SmallWide.Split164
open Matrix Submodule RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split162.Pilot
noncomputable section

abbrev Seat39 := Fin 6 ⊕ (Fin 3 ⊕ Fin 30)

def seatLabel39 : Seat39 → Fin 39
  | .inl j => ⟨8+j.val,by omega⟩
  | .inr (.inl j) => ⟨25+j.val,by omega⟩
  | .inr (.inr j) => slots j

theorem seatLabel_bijective : Function.Bijective seatLabel39 := by decide +kernel
def seatEquiv39 : Seat39 ≃ Fin 39 := Equiv.ofBijective seatLabel39 seatLabel_bijective

/-- The three independently implemented seat families partition all 39
literal third axes. Full middle matrices therefore generate the complete
projected 27×39 receiver, not merely an abstract dimension count. -/
theorem projected_receiver39
    (W : Seat39 → Matrix (Fin 27) (Fin 27) ℂ)
    (h : ∀ s,Function.Surjective (W s).mulVec) :
    span ℂ (Set.range (fun j : Seat39 × Fin 27 =>
      pair ((W j.1).col j.2) (axis (seatLabel39 j.1)))) = ⊤ := by
  apply span_of_fixed_seat_spans _ (fun j : Seat39 × Fin 27 => seatLabel39 j.1)
  intro s
  let j := seatEquiv39.symm s
  have hj : seatLabel39 j=s := seatEquiv39.apply_symm_apply s
  have hspan : span ℂ (Set.range (W j).col)=⊤ := by
    have hjj := h j
    change Function.Surjective ⇑(W j).mulVecLin at hjj
    exact (Matrix.range_mulVecLin (W j)) ▸ LinearMap.range_eq_top.mpr hjj
  apply top_unique
  rw [← hspan]
  apply span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨(j,i),hj⟩,rfl⟩

#print axioms projected_receiver39
end
end RectangularH3.SmallWide.Split164
