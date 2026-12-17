import FourierProviderSpec132
import ShortBatch131

/-! Proof-only conversion to the checked short conic witness. -/
namespace RectangularH3.FortyEight.Mixed
open RectangularH3.FortyEight.Mixed.Fourier129 RectangularH3.FortyEight.FourierShort

theorem short_geometry132 : ShortGeometry132 := by
  intro r a b c p g s I inst owner slice i slots hp hwidth hg hroom _ hsp ha hr hlo hbudget huse
  let _ : NeZero p := ⟨hp.ne'⟩
  let _ : NeZero b := ⟨(hp.trans hwidth).ne'⟩
  have hg' : g-1+1=g := by omega
  have hroom' : p+(g-1)*p≤b := by
    calc
      p+(g-1)*p = (g-1+1)*p := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm p]
      _ = g*p := by rw [hg']
      _ ≤ b := hroom
  obtain ⟨pivot,z,hz,_⟩ := short_nonintegral_batch131 slots hwidth hroom'
    (by omega) hsp.le (by rwa [hg']) (by rwa [hg']) hr (by rwa [hg'])
  exact ⟨pivot,z,hz⟩

#print axioms short_geometry132
end RectangularH3.FortyEight.Mixed
