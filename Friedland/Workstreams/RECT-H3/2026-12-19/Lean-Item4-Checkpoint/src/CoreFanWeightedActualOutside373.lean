import CoreFanWeightedOutsideOpen371
import CoreFanWeightedActualRelation372

/-! Outside relation coefficients have the same active/inactive status
on a single generic literal Gram chart. The transport uses the actual
radial columns, not an assumed permutation action on abstract planes. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
open scoped Matrix
noncomputable section
variable {a b c r : ℕ} {I J T : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype T] [DecidableEq T]
local notation "A" => Arm293 a b c r

theorem fan_weighted_actual_outside_open373
    (e : I ⊕ J ≃ Fiber293 a b c) (t : T → Fin r)
    (hD : fanRawPolyDen307 (r:=r) e ≠ 0) :
    Generic (fun x : A ⊕ J → ℂ => eval x (fanRawPolyDen307 e) ≠ 0 ∧
      ∀ (j k : {i : Fin r // i ∉ Set.range t}),
        fanOutsideActive371 (fanWeightedActualRel372 Sum.inl (fanRawWord307 e) t)
          (.inr j.val) x →
        fanOutsideActive371 (fanWeightedActualRel372 Sum.inl (fanRawWord307 e) t)
          (.inr k.val) x) := by
  classical
  let M := fanWeightedActualRel372 Sum.inl (fanRawWord307 e) t
  have hP : Generic (fun x : A ⊕ J → ℂ => eval x (fanRawPolyDen307 e) ≠ 0) :=
    ⟨_,hD,fun _ h => h⟩
  apply fan_outside_active_transport_open371 M (fun i : {i : Fin r // i ∉ Set.range t} =>
    Sum.inr i.val) _ hP
  intro j k
  let π : Equiv.Perm (Fin r) := Equiv.swap j.val k.val
  have hπ (i : T) : π (t i)=t i :=
    Equiv.swap_apply_of_ne_of_ne (fun h => j.property ⟨i,h⟩)
      (fun h => k.property ⟨i,h⟩)
  let τ : Equiv.Perm (FanRelCols372 T a b c r) := Equiv.sumCongr (Equiv.refl _) π
  refine ⟨fanRawWordPerm308 π,?_⟩
  intro x hx
  rintro ⟨u,hu,hne⟩
  have hMat := fan_weighted_actual_rel_relabel372 e t π hπ x hx
  change (M.map (eval (x ∘ fanRawWordPerm308 π))).mulVec u=0 at hu
  rw [hMat] at hu
  change ((M.map (eval x)).submatrix (Equiv.refl _) τ).mulVec u=0 at hu
  rw [Matrix.submatrix_mulVec_equiv] at hu
  refine ⟨u ∘ τ.symm, ?_,?_⟩
  · funext row
    exact congrFun hu row
  · change u (.inr (π.symm k.val)) ≠ 0
    have hk : π j.val=k.val := Equiv.swap_apply_left _ _
    rw [← hk,π.symm_apply_apply]
    exact hne

#print axioms fan_weighted_actual_outside_open373
end
end RectangularH3.FortyEight.SmallWide
