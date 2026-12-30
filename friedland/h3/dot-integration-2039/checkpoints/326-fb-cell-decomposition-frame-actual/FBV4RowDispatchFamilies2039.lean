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

theorem v4_row124_dispatch : ∀ i j:V4BlockIndex 1,
    v4pairDispatch 1 i j=0 ∨
    v4pairDispatch 1 i j=1 ∨
    v4pairDispatch 1 i j=5 ∨
    v4pairDispatch 1 i j=6 ∨
    v4pairDispatch 1 i j=7:=by
  decide +kernel

theorem v4_row124_local (h0:V4LocalWitness 0) (h1:V4LocalWitness 1) (h5:V4LocalWitness 5) (h6:V4LocalWitness 6) (h7:V4LocalWitness 7):
    ∀ i j:V4BlockIndex 1,V4LocalWitness (v4pairDispatch 1 i j):=by
  intro i j
  rcases v4_row124_dispatch i j with e|e|e|e|e
  · rw [e]
    exact h0
  · rw [e]
    exact h1
  · rw [e]
    exact h5
  · rw [e]
    exact h6
  · rw [e]
    exact h7

theorem v4_row154_dispatch : ∀ i j:V4BlockIndex 2,
    v4pairDispatch 2 i j=8 ∨
    v4pairDispatch 2 i j=9 ∨
    v4pairDispatch 2 i j=10 ∨
    v4pairDispatch 2 i j=11 ∨
    v4pairDispatch 2 i j=12 ∨
    v4pairDispatch 2 i j=13 ∨
    v4pairDispatch 2 i j=14 ∨
    v4pairDispatch 2 i j=15 ∨
    v4pairDispatch 2 i j=16 ∨
    v4pairDispatch 2 i j=17 ∨
    v4pairDispatch 2 i j=18:=by
  decide +kernel

theorem v4_row154_local (h8:V4LocalWitness 8) (h9:V4LocalWitness 9) (h10:V4LocalWitness 10) (h11:V4LocalWitness 11) (h12:V4LocalWitness 12) (h13:V4LocalWitness 13) (h14:V4LocalWitness 14) (h15:V4LocalWitness 15) (h16:V4LocalWitness 16) (h17:V4LocalWitness 17) (h18:V4LocalWitness 18):
    ∀ i j:V4BlockIndex 2,V4LocalWitness (v4pairDispatch 2 i j):=by
  intro i j
  rcases v4_row154_dispatch i j with e|e|e|e|e|e|e|e|e|e|e
  · rw [e]
    exact h8
  · rw [e]
    exact h9
  · rw [e]
    exact h10
  · rw [e]
    exact h11
  · rw [e]
    exact h12
  · rw [e]
    exact h13
  · rw [e]
    exact h14
  · rw [e]
    exact h15
  · rw [e]
    exact h16
  · rw [e]
    exact h17
  · rw [e]
    exact h18

#print axioms v4_row125_dispatch
#print axioms v4_row125_local
#print axioms v4_row124_dispatch
#print axioms v4_row124_local
#print axioms v4_row154_dispatch
#print axioms v4_row154_local
end RectangularH3.FBOriginalV24
