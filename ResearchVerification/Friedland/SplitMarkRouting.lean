import Mathlib

namespace ResearchVerification
namespace FriedlandSplitMarkRouting

/-- Individual lane evaluations suffice if each lane has spanning tests. -/
theorem splitLaneZero {K Y Z : Type*} [Field K] [AddCommGroup Y]
    [Module K Y] [AddCommGroup Z] [Module K Z]
    (H : Y →ₗ[K] (Z →ₗ[K] K)) (A : Set Y) (B : Y → Set Z)
    (hA : Submodule.span K A = ⊤)
    (hB : ∀ y ∈ A, Submodule.span K (B y) = ⊤)
    (h : ∀ y ∈ A, ∀ z ∈ B y, H y z = 0) : ∀ y z, H y z = 0 := by
  have hz : ∀ y ∈ A, H y = 0 := by
    intro y hy
    apply LinearMap.ext
    intro z
    have hs : Submodule.span K (B y) ≤ LinearMap.ker (H y) :=
      Submodule.span_le.mpr (fun w hw => LinearMap.mem_ker.mpr (h y hy w hw))
    have hm : z ∈ Submodule.span K (B y) := by
      rw [hB y hy]
      exact Submodule.mem_top
    exact LinearMap.mem_ker.mp (hs hm)
  have hs : Submodule.span K A ≤ LinearMap.ker H :=
    Submodule.span_le.mpr (fun y hy => LinearMap.mem_ker.mpr (hz y hy))
  intro y z
  have hm : y ∈ Submodule.span K A := by
    rw [hA]
    exact Submodule.mem_top
  exact congrArg (fun f : Z →ₗ[K] K => f z) (LinearMap.mem_ker.mp (hs hm))

/-- Count individual marked evaluations per lane. -/
theorem laneCount (g L k q : ℤ) :
    k*(g*L)+q*g = g*((k+1)*L+q)-g*L := by ring

/-- Remaining slots after reserving predecessor and split labels. -/
theorem fullSlotBudget (a k q l g : ℤ) (h : a+g-2 ≤ l*(k+q)) :
    a-2-q*l ≤ k*l-g := by nlinarith

/-- All dummy points can be sent by the cyclic routing exactly. -/
theorem dummyBudget (a m b L l k q : ℤ)
    (hs : a+b-2 = l*((k+1)*L+q)) :
    k*L*l+q*l-(a+m-2) = b-m-L*l := by linear_combination hs.symm

/-- Exact (unrounded) marked dimension identity. -/
theorem perfectBudget (a g L l k q : ℤ) :
    (g*((k+1)*L+q))*(a*L*l) = (a*g*L)*(l*((k+1)*L+q)) := by ring

/-- Twice the perfect dimension identity for the even-a family. -/
theorem evenFamilyPerfect (a : ℤ) :
    a*(3*a)*((2*a-1)*(3*a-4)) =
    (a*(3*a-4))*(2*(a+3*a-2)+(2*a-1)*(3*a-4)) := by ring

end FriedlandSplitMarkRouting
#print axioms FriedlandSplitMarkRouting.splitLaneZero
#print axioms FriedlandSplitMarkRouting.laneCount
#print axioms FriedlandSplitMarkRouting.fullSlotBudget
#print axioms FriedlandSplitMarkRouting.dummyBudget
#print axioms FriedlandSplitMarkRouting.perfectBudget
#print axioms FriedlandSplitMarkRouting.evenFamilyPerfect
end ResearchVerification

