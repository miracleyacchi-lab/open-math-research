import HallMask0411

namespace RectangularH3.Backwards107

theorem ofFn_all_true0411 {n : ℕ} {f : Fin n→Bool}
    (h : (List.ofFn f).all id=true) (i : Fin n) : f i=true :=
  (List.all_eq_true.mp h) (f i) (List.mem_ofFn.mpr ⟨i,rfl⟩)

def hallEdgeCheck0411 (d : Fin 7→ℕ) (code : ℕ) (i g : Fin 7) : Bool :=
  if code.testBit g.val then
    if (code/128).testBit i.val then true else !(widthEdge0411 d i g)
  else true

def hallCheck0411 (d : Fin 7→ℕ) (code : ℕ) : Bool :=
  decide ((hallMaskSet0411 (code/128)).card<(hallMaskSet0411 code).card) &&
    (List.ofFn fun i : Fin 7 =>
      (List.ofFn fun g : Fin 7 => hallEdgeCheck0411 d code i g).all id).all id

theorem hall_check_sound0411 {d : Fin 7→ℕ} {code : ℕ} (h : hallCheck0411 d code=true) :
    HallCertificate0411 d code := by
  unfold hallCheck0411 at h
  obtain ⟨hc,he⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true hc,?_⟩
  intro i g hg hEdge
  have h' := ofFn_all_true0411 (ofFn_all_true0411 he i) g
  unfold hallEdgeCheck0411 at h'
  rw [hg] at h'
  cases ht : (code/128).testBit i.val with
  | false => simp [ht,hEdge] at h'
  | true => rfl

/-- A bounded digit enumeration is separate from proof construction.
The recursive Boolean aggregate is verified by the kernel, not native
execution. -/
def hallPrefixCheck0411 (d0 d1 d2 d3 d4 d5 : Fin 5) (code : ℕ) : Bool :=
  if 9≤widthPrefixSum0411 d0 d1 d2 d3 d4 d5 ∧
      widthPrefixSum0411 d0 d1 d2 d3 d4 d5≤13
  then hallCheck0411 (widthVector0411 d0 d1 d2 d3 d4 d5) code
  else true

theorem hall_prefix_check_sound0411 {d0 d1 d2 d3 d4 d5 : Fin 5} {code : ℕ}
    (h : hallPrefixCheck0411 d0 d1 d2 d3 d4 d5 code=true)
    (hl : 9≤widthPrefixSum0411 d0 d1 d2 d3 d4 d5)
    (hu : widthPrefixSum0411 d0 d1 d2 d3 d4 d5≤13) :
    HallCertificate0411 (widthVector0411 d0 d1 d2 d3 d4 d5) code := by
  apply hall_check_sound0411
  simpa only [hallPrefixCheck0411,if_pos (And.intro hl hu)] using h

#print axioms hall_prefix_check_sound0411
end RectangularH3.Backwards107
