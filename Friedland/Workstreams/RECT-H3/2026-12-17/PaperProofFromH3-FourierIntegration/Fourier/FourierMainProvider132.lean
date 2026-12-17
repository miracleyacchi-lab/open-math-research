
import FourierProviderSpec132
import FourierMainLocal131

/-! Proof-only bridge to the existing checked actual main conic witness. -/
namespace RectangularH3.FortyEight.Mixed
open RectangularH3.FortyEight.Mixed.Fourier129 RectangularH3.FortyEight.Fourier.Main

theorem main_geometry132 : MainGeometry132 := by
  intro r a b c p g s I inst owner slice i slots hp hpb hg hs hsp ha hr hlo hbudget huse
  obtain ⟨pivot,z,hz,_⟩ :=
    main_nonintegral_local_witness131 slots hp hpb hg hs hsp ha hr hlo hbudget huse
  exact ⟨pivot,z,hz⟩

#print axioms main_geometry132
end RectangularH3.FortyEight.Mixed
