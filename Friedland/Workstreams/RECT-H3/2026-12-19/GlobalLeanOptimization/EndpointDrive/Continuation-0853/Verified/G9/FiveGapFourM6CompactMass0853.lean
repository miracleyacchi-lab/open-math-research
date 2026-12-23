import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega
namespace RectangularH3.Backwards107

private def ownerM6 (d0 d1 d2 d3 d4 : ℕ) : ℕ :=
  (12+d0+d2+d4-d1-d3)/2
private def needM6 (u v : ℕ) : ℕ :=
  (12-u)*(16-(u+v))-(31-u-v)

-- Only the 32 width words are checked. All five owner widths are forced
-- by the cyclic equations; no owner-table enumeration is needed.
private theorem finite_mass_M6 : ∀ d0 d1 d2 d3 d4 : Fin 2,
    d0.val+d1.val+d2.val+d3.val+d4.val=2 →
    let M0 := ownerM6 d0.val d1.val d2.val d3.val d4.val
    let M1 := ownerM6 d1.val d2.val d3.val d4.val d0.val
    let M2 := ownerM6 d2.val d3.val d4.val d0.val d1.val
    let M3 := ownerM6 d3.val d4.val d0.val d1.val d2.val
    let M4 := ownerM6 d4.val d0.val d1.val d2.val d3.val
    d0.val*M0+d1.val*M1+d2.val*M2+d3.val*M3+d4.val*M4 <
      needM6 M0 M4+needM6 M1 M0+needM6 M2 M1+needM6 M3 M2+needM6 M4 M3 := by
  decide +kernel

/-- Small proof of the single m=6 mass obstruction, sharing the
literal width conditions of the existing grouped mass theorem. -/
theorem no_gap_four_mass_m6_compact0853 (M0 M1 M2 M3 M4 d0 d1 d2 d3 d4 : ℕ)
    (w0 : d0≤1) (w1 : d1≤1) (w2 : d2≤1) (w3 : d3≤1) (w4 : d4≤1)
    (hSum : d0+d1+d2+d3+d4=2)
    (h0 : M0+M1=12+d0) (h1 : M1+M2=12+d1) (h2 : M2+M3=12+d2)
    (h3 : M3+M4=12+d3) (h4 : M4+M0=12+d4)
    (hMass : ((12-M0)*(16-(M0+M4))-(31-M0-M4))+
      ((12-M1)*(16-(M1+M0))-(31-M1-M0))+
      ((12-M2)*(16-(M2+M1))-(31-M2-M1))+
      ((12-M3)*(16-(M3+M2))-(31-M3-M2))+
      ((12-M4)*(16-(M4+M3))-(31-M4-M3))≤
        d0*M0+d1*M1+d2*M2+d3*M3+d4*M4) : False := by
  have mm0 : M0=ownerM6 d0 d1 d2 d3 d4 := by unfold ownerM6; omega
  have mm1 : M1=ownerM6 d1 d2 d3 d4 d0 := by unfold ownerM6; omega
  have mm2 : M2=ownerM6 d2 d3 d4 d0 d1 := by unfold ownerM6; omega
  have mm3 : M3=ownerM6 d3 d4 d0 d1 d2 := by unfold ownerM6; omega
  have mm4 : M4=ownerM6 d4 d0 d1 d2 d3 := by unfold ownerM6; omega
  have h := finite_mass_M6 ⟨d0,by omega⟩ ⟨d1,by omega⟩ ⟨d2,by omega⟩ ⟨d3,by omega⟩ ⟨d4,by omega⟩ hSum
  change d0*(ownerM6 d0 d1 d2 d3 d4)+d1*(ownerM6 d1 d2 d3 d4 d0)+
      d2*(ownerM6 d2 d3 d4 d0 d1)+d3*(ownerM6 d3 d4 d0 d1 d2)+
      d4*(ownerM6 d4 d0 d1 d2 d3) <
      needM6 (ownerM6 d0 d1 d2 d3 d4) (ownerM6 d4 d0 d1 d2 d3)+
      needM6 (ownerM6 d1 d2 d3 d4 d0) (ownerM6 d0 d1 d2 d3 d4)+
      needM6 (ownerM6 d2 d3 d4 d0 d1) (ownerM6 d1 d2 d3 d4 d0)+
      needM6 (ownerM6 d3 d4 d0 d1 d2) (ownerM6 d2 d3 d4 d0 d1)+
      needM6 (ownerM6 d4 d0 d1 d2 d3) (ownerM6 d3 d4 d0 d1 d2) at h
  rw [←mm0,←mm1,←mm2,←mm3,←mm4] at h
  exact Nat.not_lt_of_ge hMass h

#print axioms no_gap_four_mass_m6_compact0853
end RectangularH3.Backwards107
