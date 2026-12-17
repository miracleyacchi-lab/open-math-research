import CenteredNonuniform145

namespace RectangularH3.Centered.FloorRoster
open Packet
abbrev NonuniformFormat145 := Nat × Nat × Nat × Nat
def nonuniformCatalog145 : List NonuniformFormat145 := [
 (28,48,135,869),(29,35,105,639),(30,52,139,991),(30,53,145,1021),
 (31,46,128,900),(32,57,161,1185),(33,55,163,1189),(35,65,179,1471),
 (36,66,187,1549),(38,39,134,951),(40,75,213,1961),(42,81,217,2185),
 (43,59,181,1635),(44,84,239,2421),(47,72,220,2210)]

def nonuniformChecks145 (a b c r : ℕ) : Prop :=
  if ha : 4 ≤ a then 0 < r ∧ r = (a*b*c+(a+b+c-2)-1)/(a+b+c-2) ∧
  (∀ i : Fin a, size r i < b ∧ b ≤ 2*size r i) ∧
  (∀ g : Fin a,
    let g0 := reverse g ⟨0, by omega⟩
    let i := reverse g ⟨1, by omega⟩
    let j := reverse g ⟨2, by omega⟩
    let e := c - (size r g + size r g0)
    let k := b - size r g
    let d := fun s => size r s + size r (succ s) - b
    size r g + size r g0 ≤ c ∧ size r i+size r j ≤ e ∧ d i < k ∧ d j < k ∧
      e*k - (r-size r g-size r g0) ≤ size r i*d i)
  else False

instance (a b c r : ℕ) : Decidable (nonuniformChecks145 a b c r) := by
  unfold nonuniformChecks145
  split <;> infer_instance

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem nonuniformCatalog_pass145 :
    nonuniformCatalog145.all (fun q => decide (nonuniformChecks145 q.1 q.2.1 q.2.2.1 q.2.2.2)) = true := by
  decide +kernel

theorem nonuniformCatalog_grid145 {a b c r : ℕ} (h : (a,b,c,r) ∈ nonuniformCatalog145) :
    GridSpan a b c ((a*b*c+(a+b+c-2)-1)/(a+b+c-2)) := by
  have hcheck : nonuniformChecks145 a b c r :=
    of_decide_eq_true (List.all_eq_true.mp nonuniformCatalog_pass145 _ h)
  unfold nonuniformChecks145 at hcheck
  split at hcheck
  next ha =>
    rcases hcheck with ⟨hr, he, hb, hgroups⟩
    rw [←he]
    apply allPrimaryGrid145 ha hr (fun i => (hb i).1) _ (fun g => (hgroups g).1)
      (fun g => (hgroups g).2)
    intro i j
    have hi := (hb i).2
    have hj := (hb j).2
    omega
  next => contradiction

#print axioms nonuniformCatalog_grid145
end RectangularH3.Centered.FloorRoster
