import ProjectiveCoordinateCoflagAssembly141
import Mathlib.Algebra.Order.Floor.Div

/-! Numerical H3 hypotheses imply exactly the outside-cell capacity and
genuine-source defect inequality needed by the checked coordinate coflag
assembly. No extra size/aspect assumptions are introduced. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section

theorem strict_rectangular_H3_contact_arithmetic141
    (a b c d : ℕ) (ha : 4≤a) (hab : a≤b)
    (hc : c<(a-1)*(b-1)) (hd : d<a*b*c) :
    let L := a+b-2
    let r := (a*b*c) ⌈/⌉ (L+c)
    r-1≤(a-1)*(b-1) ∧ d+2*r<r*(a+(b+c)) := by
  let L := a+b-2
  let D := (a-1)*(b-1)
  let r := (a*b*c) ⌈/⌉ (L+c)
  change r-1≤D ∧ d+2*r<r*(a+(b+c))
  have hLc : 0<L+c := by dsimp [L]; omega
  have hL : L=(a-1)+(b-1) := by dsimp [L]; omega
  have hA : (a-1)+1=a := by omega
  have hB : (b-1)+1=b := by omega
  have hAB : a*b=D+L+1 := by
    calc
      a*b = ((a-1)+1)*((b-1)+1) := by rw [hA,hB]
      _ = D+L+1 := by rw [hL]; dsimp only [D]; ring
  have hR : r≤D+1 := (ceilDiv_le_iff_le_mul hLc).mpr (by
    calc
      a*b*c=(D+1)*c+L*c := by rw [hAB]; ring
      _ ≤ (D+1)*c+L*(D+1) := Nat.add_le_add_left (Nat.mul_le_mul_left L (by omega)) _
      _ = (L+c)*(D+1) := by ring)
  have hCov : a*b*c≤(L+c)*r := by
    exact (ceilDiv_le_iff_le_mul (b:=a*b*c) (c:=r) hLc).mp le_rfl
  have hSum : a+(b+c)=L+c+2 := by dsimp [L]; omega
  refine ⟨by omega,?_⟩
  calc
    d+2*r < (L+c)*r+2*r := by omega
    _ = r*(a+(b+c)) := by rw [hSum]; ring

#print axioms strict_rectangular_H3_contact_arithmetic141
end
end RectangularH3.Projective
