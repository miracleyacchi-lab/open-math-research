import SplitBatch27
import SplitFin26
import SplitGridBridge26
import SplitLeaf26
import PlateauEndpoint

namespace RectangularH3.SplitBatch27
open Split26 Packet.Atlas

theorem grid_of_routed {z : ℕ} (h : Routed z) :
    GridSpan (z%32) (z/32%128) (z/4096)
      (expected (z%32) (z/32%128) (z/4096)) := by
  have hr (a b c : ℕ) : rank a b c = expected a b c := by
    rw [expected,Nat.ceilDiv_eq_add_pred_div]
    rfl
  rw [← hr]
  exact grid_of_realized (route_sound small_realized h)

theorem Batch.grid {l : List ℕ} (h : Batch l) {z : ℕ} (hz : z ∈ l) :
    GridSpan (z%32) (z/32%128) (z/4096)
      (expected (z%32) (z/32%128) (z/4096)) :=
  grid_of_routed (h.one hz)

theorem Batch.key {l : List ℕ} (h : Batch l) {a b c : ℕ}
    (ha : a < 32) (hb : b < 128) (hz : a + 32*b + 4096*c ∈ l) :
    GridSpan a b c (expected a b c) := by
  have he := h.grid hz
  rw [show (a+32*b+4096*c)%32=a by omega,
      show (a+32*b+4096*c)/32%128=b by omega,
      show (a+32*b+4096*c)/4096=c by omega] at he
  exact he

#print axioms Batch.key

/-- Project only inside a verified common critical-rank interval. -/
theorem Batch.project {l : List ℕ} (h : Batch l) {z a b c : ℕ} (hz : z ∈ l)
    (ha : a = z%32) (hb : b = z/32%128) (hc : c ≤ z/4096)
    (hr : expected a b c = expected a b (z/4096)) :
    GridSpan a b c (expected a b c) := by
  subst a b
  exact grid_on_smaller_critical_plateau hc hr (complex_of_grid (h.grid hz))

theorem Batch.endpoint {l : List ℕ} (h : Batch l) {z a b c cap : ℕ} (hz : z ∈ l)
    (ha : a = z%32) (hb : b = z/32%128)
    (ht : plateauTop a b (expected a b c) cap = z/4096)
    (hs : Strict a b c) (hcap : c ≤ cap) : GridSpan a b c (expected a b c) := by
  obtain ⟨hc,_,hr,_⟩ := plateauTop_spec hs hcap
  rw [ht] at hc hr
  exact h.project hz ha hb hc hr.symm

#print axioms grid_of_routed
#print axioms Batch.grid
#print axioms Batch.project
#print axioms Batch.endpoint
end RectangularH3.SplitBatch27
