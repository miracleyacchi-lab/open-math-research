import BandPhysicalWindows

namespace RectangularH3.LowDeficit.BAND

open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- Same marks and seed as the archived D8 replay, independently of the older
THIRD catalogue's Boolean selector. -/
abbrev case3aD8Input1104 : EndpointInput := ⟨13,38,375,57,1,0,56,3000⟩

theorem case3aD8Input_parameters1104 :
    expected 13 38 375 = 437 ∧
    case3aD8Input1104.r = 437 ∧ case3aD8Input1104.L = 49 ∧
    case3aD8Input1104.f = 8 ∧ case3aD8Input1104.windowCount = 62 := by
  decide +kernel

private abbrev d8 := case3aD8Input1104

/-- Shrink the physical window equation to the coordinates from which the
archived generator actually draws weights, without changing the raw mark. -/
def case3aD8WindowWeight1104 (j : Fin 62) (i : Fin 375) : ZMod 1009 :=
  if j.val*49/8 ≤ i.val ∧ i.val < min 375 (((j.val+1)*49+7)/8) then
    (d8.bandWeight j.val i.val : ZMod 1009)
  else 0

theorem case3aD8WindowWeight_actual1104 (j : Fin 62) (i : Fin 375) :
    d8.coordZ (⟨d8.c+j.val, by have := j.isLt; change 375+j.val < 437; omega⟩ : Fin d8.r) i =
      case3aD8WindowWeight1104 j i := by
  rw [EndpointInput.coordZ_on_window d8 j.val j.isLt
    (by have := j.isLt; change 375+j.val < 437; omega)]
  have hstart : d8.winStart j.val = j.val*49/8 := by
    by_cases h : j.val=0
    · simp [EndpointInput.winStart, h]
    · simp [EndpointInput.winStart,
        EndpointInput.L, EndpointInput.f, h]
  change (if d8.winStart j.val ≤ i.val ∧
      i.val < min 375 (((j.val+1)*49+7)/8) then
        (d8.bandWeight j.val i.val : ZMod 1009) else 0) =
    case3aD8WindowWeight1104 j i
  rw [hstart]
  rfl

/-- Every weighted row supplied to the archived D8 process is an equation of
the one physical transposed tangent at the original window's mark. -/
theorem case3aD8Window_equations1104
    (u : TensorIndex d8.a d8.b d8.c → ZMod 1009)
    (h : ((tangentMatrix d8.coordX d8.coordY d8.coordZ)ᵀ).mulVec u = 0)
    (j : Fin 62) :
    let t : Fin d8.r := ⟨d8.c+j.val, by have := j.isLt; change 375+j.val < 437; omega⟩
    (∀ i : Fin d8.a, (∑ s : Fin 375, case3aD8WindowWeight1104 j s *
        ∑ v : Fin 38, d8.coordY t v * u (i,v,s)) = 0) ∧
    (∀ v : Fin d8.b, (∑ s : Fin 375, case3aD8WindowWeight1104 j s *
        ∑ i : Fin 13, d8.coordX t i * u (i,v,s)) = 0) := by
  intro t
  have hm (s : Fin 375) : d8.coordZ t s = case3aD8WindowWeight1104 j s :=
    case3aD8WindowWeight_actual1104 j s
  constructor
  · intro i
    have hi := congrFun h (t, .inl i)
    rw [literal_first_arm d8.coordX d8.coordY d8.coordZ u t i,
      contraction_of_weighted_slices] at hi
    simpa only [hm, Pi.zero_apply] using hi
  · intro v
    have hv := congrFun h (t, .inr (.inl v))
    rw [literal_second_arm d8.coordX d8.coordY d8.coordZ u t v,
      contraction_of_weighted_slices] at hv
    simpa only [hm, Pi.zero_apply] using hv

#print axioms case3aD8Input_parameters1104
#print axioms case3aD8WindowWeight_actual1104
#print axioms case3aD8Window_equations1104
end RectangularH3.LowDeficit.BAND
