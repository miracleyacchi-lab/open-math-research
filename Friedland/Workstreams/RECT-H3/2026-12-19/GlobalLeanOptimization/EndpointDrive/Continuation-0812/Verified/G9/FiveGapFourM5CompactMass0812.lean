import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega
namespace RectangularH3.Backwards107

private def ownerM5 (d0 d1 d2 d3 d4 : ℕ) : ℕ :=
  (10+d0+d2+d4-d1-d3)/2
private def needM5 (u v : ℕ) : ℕ :=
  (10-u)*(14-(u+v))-(26-u-v)

-- Only the 32 width words are checked. All five owner widths are forced
-- by the cyclic equations; no owner-table enumeration is needed.
private theorem finite_mass_M5 : ∀ d0 d1 d2 d3 d4 : Fin 2,
    d0.val+d1.val+d2.val+d3.val+d4.val=2 →
    let M0 := ownerM5 d0.val d1.val d2.val d3.val d4.val
    let M1 := ownerM5 d1.val d2.val d3.val d4.val d0.val
    let M2 := ownerM5 d2.val d3.val d4.val d0.val d1.val
    let M3 := ownerM5 d3.val d4.val d0.val d1.val d2.val
    let M4 := ownerM5 d4.val d0.val d1.val d2.val d3.val
    d0.val*M0+d1.val*M1+d2.val*M2+d3.val*M3+d4.val*M4 <
      needM5 M0 M4+needM5 M1 M0+needM5 M2 M1+needM5 M3 M2+needM5 M4 M3 := by
  decide +kernel

/-- Small proof of the single m=5 mass obstruction, sharing the
literal width conditions of the existing grouped mass theorem. -/
theorem no_gap_four_mass_m5_compact0812 (M0 M1 M2 M3 M4 d0 d1 d2 d3 d4 : ℕ)
    (w0 : d0≤1) (w1 : d1≤1) (w2 : d2≤1) (w3 : d3≤1) (w4 : d4≤1)
    (hSum : d0+d1+d2+d3+d4=2)
    (h0 : M0+M1=10+d0) (h1 : M1+M2=10+d1) (h2 : M2+M3=10+d2)
    (h3 : M3+M4=10+d3) (h4 : M4+M0=10+d4)
    (hMass : ((10-M0)*(14-(M0+M4))-(26-M0-M4))+
      ((10-M1)*(14-(M1+M0))-(26-M1-M0))+
      ((10-M2)*(14-(M2+M1))-(26-M2-M1))+
      ((10-M3)*(14-(M3+M2))-(26-M3-M2))+
      ((10-M4)*(14-(M4+M3))-(26-M4-M3))≤
        d0*M0+d1*M1+d2*M2+d3*M3+d4*M4) : False := by
  have mm0 : M0=ownerM5 d0 d1 d2 d3 d4 := by unfold ownerM5; omega
  have mm1 : M1=ownerM5 d1 d2 d3 d4 d0 := by unfold ownerM5; omega
  have mm2 : M2=ownerM5 d2 d3 d4 d0 d1 := by unfold ownerM5; omega
  have mm3 : M3=ownerM5 d3 d4 d0 d1 d2 := by unfold ownerM5; omega
  have mm4 : M4=ownerM5 d4 d0 d1 d2 d3 := by unfold ownerM5; omega
  have h := finite_mass_M5 ⟨d0,by omega⟩ ⟨d1,by omega⟩ ⟨d2,by omega⟩ ⟨d3,by omega⟩ ⟨d4,by omega⟩ hSum
  change d0*(ownerM5 d0 d1 d2 d3 d4)+d1*(ownerM5 d1 d2 d3 d4 d0)+
      d2*(ownerM5 d2 d3 d4 d0 d1)+d3*(ownerM5 d3 d4 d0 d1 d2)+
      d4*(ownerM5 d4 d0 d1 d2 d3) <
      needM5 (ownerM5 d0 d1 d2 d3 d4) (ownerM5 d4 d0 d1 d2 d3)+
      needM5 (ownerM5 d1 d2 d3 d4 d0) (ownerM5 d0 d1 d2 d3 d4)+
      needM5 (ownerM5 d2 d3 d4 d0 d1) (ownerM5 d1 d2 d3 d4 d0)+
      needM5 (ownerM5 d3 d4 d0 d1 d2) (ownerM5 d2 d3 d4 d0 d1)+
      needM5 (ownerM5 d4 d0 d1 d2 d3) (ownerM5 d3 d4 d0 d1 d2) at h
  rw [←mm0,←mm1,←mm2,←mm3,←mm4] at h
  exact Nat.not_lt_of_ge hMass h

#print axioms no_gap_four_mass_m5_compact0812
end RectangularH3.Backwards107
