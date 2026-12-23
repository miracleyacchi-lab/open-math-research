import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega
namespace RectangularH3.Backwards107

private def ownerM4 (d0 d1 d2 d3 d4 : ℕ) : ℕ :=
  (8+d0+d2+d4-d1-d3)/2
private def needM4 (u v : ℕ) : ℕ :=
  (8-u)*(12-(u+v))-(21-u-v)

/-- The width word determines the five original owners. At m=4 the
only mass-feasible words have exact mass, demand entries 0 or 3 and
a width-one source with four labels. -/
private theorem finite_profile_M4 : ∀ d0 d1 d2 d3 d4 : Fin 2,
    d0.val+d1.val+d2.val+d3.val+d4.val=2 →
    let M0 := ownerM4 d0.val d1.val d2.val d3.val d4.val
    let M1 := ownerM4 d1.val d2.val d3.val d4.val d0.val
    let M2 := ownerM4 d2.val d3.val d4.val d0.val d1.val
    let M3 := ownerM4 d3.val d4.val d0.val d1.val d2.val
    let M4 := ownerM4 d4.val d0.val d1.val d2.val d3.val
    let N0 := needM4 M0 M4
    let N1 := needM4 M1 M0
    let N2 := needM4 M2 M1
    let N3 := needM4 M3 M2
    let N4 := needM4 M4 M3
    let cap := d0.val*M0+d1.val*M1+d2.val*M2+d3.val*M3+d4.val*M4
    N0+N1+N2+N3+N4 ≤ cap →
    (N0+N1+N2+N3+N4=cap) ∧
    (N0=0∨N0=3) ∧ (N1=0∨N1=3) ∧ (N2=0∨N2=3) ∧
    (N3=0∨N3=3) ∧ (N4=0∨N4=3) ∧
    ((d0.val=1∧M0=4)∨(d1.val=1∧M1=4)∨(d2.val=1∧M2=4)∨
      (d3.val=1∧M3=4)∨(d4.val=1∧M4=4)) := by
  decide +kernel

theorem gap_four_m4_profile0853 (M0 M1 M2 M3 M4 d0 d1 d2 d3 d4 : ℕ)
    (w0 : d0≤1) (w1 : d1≤1) (w2 : d2≤1) (w3 : d3≤1) (w4 : d4≤1)
    (hSum : d0+d1+d2+d3+d4=2)
    (h0 : M0+M1=8+d0) (h1 : M1+M2=8+d1) (h2 : M2+M3=8+d2)
    (h3 : M3+M4=8+d3) (h4 : M4+M0=8+d4) :
    let N0 := (8-M0)*(12-(M0+M4))-(21-M0-M4)
    let N1 := (8-M1)*(12-(M1+M0))-(21-M1-M0)
    let N2 := (8-M2)*(12-(M2+M1))-(21-M2-M1)
    let N3 := (8-M3)*(12-(M3+M2))-(21-M3-M2)
    let N4 := (8-M4)*(12-(M4+M3))-(21-M4-M3)
    let cap := d0*M0+d1*M1+d2*M2+d3*M3+d4*M4
    N0+N1+N2+N3+N4 ≤ cap →
    (N0+N1+N2+N3+N4=cap) ∧
    (N0=0∨N0=3) ∧ (N1=0∨N1=3) ∧ (N2=0∨N2=3) ∧
    (N3=0∨N3=3) ∧ (N4=0∨N4=3) ∧
    ((d0=1∧M0=4)∨(d1=1∧M1=4)∨(d2=1∧M2=4)∨(d3=1∧M3=4)∨(d4=1∧M4=4)) := by
  have mm0 : M0=ownerM4 d0 d1 d2 d3 d4 := by unfold ownerM4; omega
  have mm1 : M1=ownerM4 d1 d2 d3 d4 d0 := by unfold ownerM4; omega
  have mm2 : M2=ownerM4 d2 d3 d4 d0 d1 := by unfold ownerM4; omega
  have mm3 : M3=ownerM4 d3 d4 d0 d1 d2 := by unfold ownerM4; omega
  have mm4 : M4=ownerM4 d4 d0 d1 d2 d3 := by unfold ownerM4; omega
  have h := finite_profile_M4 ⟨d0,by omega⟩ ⟨d1,by omega⟩ ⟨d2,by omega⟩ ⟨d3,by omega⟩ ⟨d4,by omega⟩ hSum
  rw [←mm0,←mm1,←mm2,←mm3,←mm4] at h
  exact h

/-- A target of exact mass 0 or 3 permits only entries 0 or 3
when every used weighted packet has minimum two labels. -/
theorem m4_target_packet0853 (x y z u v : ℕ)
    (hx : x=0∨2≤x) (hy : y=0∨2≤y) (hz : z=0∨2≤z)
    (hu : u=0∨2≤u) (hv : v=0∨2≤v)
    (h : x+y+z+u+v=0 ∨ x+y+z+u+v=3) :
    x=0∨x=3 := by omega

#print axioms gap_four_m4_profile0853
#print axioms m4_target_packet0853
end RectangularH3.Backwards107
