import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega
namespace RectangularH3.Backwards107
private def owner510 (d0 d1 d2 d3 d4 : ℕ) : ℕ := (5+d0+d2+d4-d1-d3)/2
private def need510 (u v : ℕ) : ℕ := (5-u)*(10-(u+v))-(14-u-v)
private theorem profile510 : ∀ d0 d1 d2 d3 d4 : Fin 3,
 d0.val+d1.val+d2.val+d3.val+d4.val=3 →
 let M0 := owner510 d0.val d1.val d2.val d3.val d4.val
 let M1 := owner510 d1.val d2.val d3.val d4.val d0.val
 let M2 := owner510 d2.val d3.val d4.val d0.val d1.val
 let M3 := owner510 d3.val d4.val d0.val d1.val d2.val
 let M4 := owner510 d4.val d0.val d1.val d2.val d3.val
 let N0 := need510 M0 M4
 let N1 := need510 M1 M0
 let N2 := need510 M2 M1
 let N3 := need510 M3 M2
 let N4 := need510 M4 M3
 let cap := d0.val*M0+d1.val*M1+d2.val*M2+d3.val*M3+d4.val*M4
 N0+N1+N2+N3+N4≤cap →
 (d0.val≤1 ∧ d1.val≤1 ∧ d2.val≤1 ∧ d3.val≤1 ∧ d4.val≤1) ∧
 ((M0=2 ∧ M4=3) ∨ (M1=2 ∧ M0=3) ∨ (M2=2 ∧ M1=3) ∨
  (M3=2 ∧ M2=3) ∨ (M4=2 ∧ M3=3)) := by
 decide +kernel
theorem five510_profile1015 (M0 M1 M2 M3 M4 d0 d1 d2 d3 d4 : ℕ)
 (w0 : d0≤2) (w1 : d1≤2) (w2 : d2≤2) (w3 : d3≤2) (w4 : d4≤2)
 (hSum : d0+d1+d2+d3+d4=3)
 (h0 : M0+M1=5+d0) (h1 : M1+M2=5+d1) (h2 : M2+M3=5+d2)
 (h3 : M3+M4=5+d3) (h4 : M4+M0=5+d4) :
 let N0 := (5-M0)*(10-(M0+M4))-(14-M0-M4)
 let N1 := (5-M1)*(10-(M1+M0))-(14-M1-M0)
 let N2 := (5-M2)*(10-(M2+M1))-(14-M2-M1)
 let N3 := (5-M3)*(10-(M3+M2))-(14-M3-M2)
 let N4 := (5-M4)*(10-(M4+M3))-(14-M4-M3)
 let cap := d0*M0+d1*M1+d2*M2+d3*M3+d4*M4
 N0+N1+N2+N3+N4≤cap →
 (d0≤1 ∧ d1≤1 ∧ d2≤1 ∧ d3≤1 ∧ d4≤1) ∧
 ((M0=2 ∧ M4=3) ∨ (M1=2 ∧ M0=3) ∨ (M2=2 ∧ M1=3) ∨
  (M3=2 ∧ M2=3) ∨ (M4=2 ∧ M3=3)) := by
 have mm0 : M0=owner510 d0 d1 d2 d3 d4 := by unfold owner510; omega
 have mm1 : M1=owner510 d1 d2 d3 d4 d0 := by unfold owner510; omega
 have mm2 : M2=owner510 d2 d3 d4 d0 d1 := by unfold owner510; omega
 have mm3 : M3=owner510 d3 d4 d0 d1 d2 := by unfold owner510; omega
 have mm4 : M4=owner510 d4 d0 d1 d2 d3 := by unfold owner510; omega
 have h := profile510 ⟨d0,by omega⟩ ⟨d1,by omega⟩ ⟨d2,by omega⟩ ⟨d3,by omega⟩ ⟨d4,by omega⟩ hSum
 rw [←mm0,←mm1,←mm2,←mm3,←mm4] at h
 exact h
#print axioms five510_profile1015
end RectangularH3.Backwards107
