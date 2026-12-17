import SecondRecordedPivots144

namespace RectangularH3.Second.Radial147

def pivotPerm : Equiv.Perm (Fin 242) := Equiv.swap ⟨42, by decide⟩ ⟨43, by decide⟩
def rawAt (i : Fin 242) : RawStep181 := radialSteps181[i.val]!

private def inputCheck : Bool :=
  decide (radialSteps181.size = 242) &&
    (List.finRange 242).all fun i =>
      let t := rawAt i
      decide (t.1 = (pivotPerm i).val ∧ t.2.1 = i.val ∧ 0 < t.2.2 ∧ t.2.2 < 1009)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1800000 in
private theorem receipt : inputCheck = true := by decide +kernel

theorem raw_size : radialSteps181.size = 242 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp receipt).1

set_option maxRecDepth 10000 in
/-- The exact radial schedule uses the transposition (42 43) on the rows.
All leading columns 0,…,241 are represented once and in order. -/
theorem raw_entry (i : Fin 242) :
    let t := rawAt i
    t.1 = (pivotPerm i).val ∧ t.2.1 = i.val ∧ 0 < t.2.2 ∧ t.2.2 < 1009 :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp receipt).2 i (List.mem_finRange i))

def pivotCol (i : Fin 242) : Fin 286 := Fin.castLE (by decide) i
def scale (i : Fin 242) : ZMod 1009 := ((rawAt i).2.2 : ℕ)
def steps : List (Fin 242 × Fin 286 × ZMod 1009) :=
  (List.finRange 242).map fun i => (pivotPerm i,pivotCol i,scale i)

theorem scale_ne_zero (i : Fin 242) : scale i ≠ 0 := by
  intro h
  have e := congrArg ZMod.val h
  change (((rawAt i).2.2 : ℕ) : ZMod 1009).val = (0 : ZMod 1009).val at e
  rw [ZMod.val_zero, ZMod.val_natCast_of_lt (raw_entry i).2.2.2] at e
  exact (Nat.ne_of_gt (raw_entry i).2.2.1) e

theorem steps_nonzero : ∀ op ∈ steps, op.2.2 ≠ 0 := by
  intro op hop
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hop
  exact scale_ne_zero i

theorem step_count : steps.length = 242 := by
  simp only [steps,List.length_map,List.length_finRange]

#print axioms receipt
#print axioms raw_entry
#print axioms steps_nonzero
end RectangularH3.Second.Radial147
