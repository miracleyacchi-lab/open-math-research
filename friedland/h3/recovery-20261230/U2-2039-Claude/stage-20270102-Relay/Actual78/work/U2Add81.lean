import U2Grow81
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 4500000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Flex81
open Pieces80
open Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly


variable {ι:Type} [Fintype ι] [DecidableEq ι] {r:ℕ} {B:Site}
variable (A:Local ℂ B) (Y P:Points B ι r → C B.K)

omit [Fintype ι] [DecidableEq ι] in
theorem unchanged (d:ι ⊕ Fin r)
    (eq:∀j,j≠.inr (.inr (.inr d)) → P j=Y j) :
    replaceY A P=replaceY A Y := by
  have h1:(fun j=>P (.inl j))=(fun j=>Y (.inl j)):=funext fun j=>eq _ (by simp)
  have h2:rightAt A P=rightAt A Y:=by
    funext j
    rcases j with j|j
    · exact eq _ (by simp)
    simp only [rightAt,Sum.elim_inr,eq (.inr (.inr (.inl j.1))) (by simp)]
  unfold replaceY
  rw [h1,h2]

theorem add (h:B.Ok) (Z:Points B ι r → C B.l) (I:Finset (ι ⊕ Fin r)) (d:ι ⊕ Fin r)
    (e:d∉I) (hit:testOne h A Y Z I) :
    ∃ y:C B.K,∀ P:Points B ι r → C B.K, P (.inr (.inr (.inr d)))=y →
      (∀j,j≠.inr (.inr (.inr d)) → P j=Y j) → testOne h A P Z (insert d I) := by
  let S:=(Repeat.Fill.Shared.adapt (replaceY A Y) Z).core h
  obtain ⟨y,hy⟩:=grow S (Sum.elim (spare Y) (rest Y)) I d e hit
  refine ⟨y,fun R hd fix=>?_⟩
  unfold testOne
  rw [unchanged A Y R d fix]
  refine hy _ ?_ ?_
  · cases d <;> exact hd
  intro j hj
  have ne:j≠d:=by rintro rfl;contradiction
  have r0:=fix (.inr (.inr (.inr j))) (by simpa using ne)
  cases j <;> exact r0

#print axioms unchanged
#print axioms add

end Flex81
end
end RectangularH3.U2Jan.High77

