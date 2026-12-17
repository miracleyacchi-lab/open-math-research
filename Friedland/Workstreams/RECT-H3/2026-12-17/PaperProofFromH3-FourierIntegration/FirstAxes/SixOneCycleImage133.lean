import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

/-! One-cycle image lemma for G49A §1.2: turning the computed nonzero
left-null row into the exact image test, by solving every nonanchor row. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators
section
variable {F : Type*} [Field F] {n : ℕ}

def cyclicPrev (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val=0 then Fin.last n else ⟨i.val-1,by omega⟩

theorem cyclicPrev_succ (i : Fin n) : cyclicPrev i.succ=i.castSucc := by
  apply Fin.ext
  simp [cyclicPrev]

def cycleColumnMap (b x : Fin (n+1) → F) (i : Fin (n+1)) : F :=
  x i + b (cyclicPrev i)*x (cyclicPrev i)

/-- For one weighted cyclic block, the rows away from any fixed anchor (here
index 0) are onto. In the presence of the actual nonzero left-null vector
the missing equation follows and no extra condition can arise. -/
theorem cycleColumnMap_image
    (b z : Fin (n+1) → F) (hz : z 0≠0)
    (hleft : ∀ x, (∑ i, z i*cycleColumnMap b x i)=0)
    (y : Fin (n+1) → F) :
    (∑ i, z i*y i)=0 ↔ ∃ x, cycleColumnMap b x = y := by
  constructor
  · intro hy
    let x : Fin (n+1) → F := Fin.induction 0
      (fun i prev => y i.succ - b i.castSucc * prev)
    have hs (i : Fin n) :
        cycleColumnMap b x i.succ = y i.succ := by
      rw [cycleColumnMap,cyclicPrev_succ]
      change (y i.succ - b i.castSucc*x i.castSucc) + b i.castSucc*x i.castSucc = y i.succ
      exact sub_add_cancel _ _
    have hsum := hleft x
    rw [Fin.sum_univ_succ] at hy hsum
    simp_rw [hs] at hsum
    have h0 := add_right_cancel (hsum.trans hy.symm)
    exact ⟨x,funext (Fin.cases ((mul_left_cancel₀ hz h0)) hs)⟩
  · rintro ⟨x,rfl⟩
    exact hleft x

#print axioms cycleColumnMap_image
end
end RectangularH3.FirstAxes.SixOne
