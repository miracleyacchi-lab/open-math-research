import FBV4LocalOriginalTemplateV5_2039

/- Exact per-format dispatch families. These are only the literal finite
   shape metadata; no local rank test. A single V.4 format need not wait
   for the local witness types of the other two original formats. -/
namespace RectangularH3.FBOriginalV24
theorem v4_row125_dispatch : ∀ i j:V4BlockIndex 0,
    v4pairDispatch 0 i j=0 ∨
    v4pairDispatch 0 i j=1 ∨
    v4pairDispatch 0 i j=2 ∨
    v4pairDispatch 0 i j=3 ∨
    v4pairDispatch 0 i j=4:=by
  decide +kernel

theorem v4_row125_local (h0:V4LocalWitness 0) (h1:V4LocalWitness 1) (h2:V4LocalWitness 2) (h3:V4LocalWitness 3) (h4:V4LocalWitness 4):
    ∀ i j:V4BlockIndex 0,V4LocalWitness (v4pairDispatch 0 i j):=by
  intro i j
  rcases v4_row125_dispatch i j with e|e|e|e|e
  · rw [e]
    exact h0
  · rw [e]
    exact h1
  · rw [e]
    exact h2
  · rw [e]
    exact h3
  · rw [e]
    exact h4

#print axioms v4_row125_dispatch
#print axioms v4_row125_local
end RectangularH3.FBOriginalV24
