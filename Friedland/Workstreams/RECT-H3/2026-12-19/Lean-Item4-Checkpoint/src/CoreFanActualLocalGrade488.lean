import CoreFanActualCoefficientPregrade485
import CoreFanActualGradeTransport486
import CoreFanActualGradePartition455

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
open scoped TensorProduct

/-- A single actual coefficient grade from the common raw Gram chart.
Both tensor memberships and outside widths refer to the original spans.
The omitted contact span is kept as an explicit premise. -/
theorem actual_local_grade488 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=r) s ≠ 0) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let Z := actualCoefficient460 Sum.inl (fanRawWord307 s) x
      ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (B : Fin r → Submodule ℂ V),
      let M := labelledContactTensor403 (fun i => Z {i}) B
      ∀ (U : Finset (Fin r)) (i k : Fin r), i ∉ U → k ∉ U → k ≠ i →
        omittedContact453 B i = ⊤ →
      let C := Z U
      let T := (Z (insert i U)).comap C.subtype
      let N := M.comap (C.subtype.rTensor V)
      let D := ⨆ j : U, B j.val
      let d := finrank ℂ (Z (insert i U)) - finrank ℂ (Z (insert k (insert i U)))
      finrank ℂ (C ⧸ T)*finrank ℂ D + d*finrank ℂ (V ⧸ D) +
        finrank ℂ ↥(N ⊓ range (T.subtype.rTensor V)) ≤ finrank ℂ N) := by
  classical
  apply ((actual_coefficient_exchange482 s hD).and (raw_coefficient_symmetric460 s hD)).mono
  intro x ⟨hEx,hSym⟩
  dsimp only
  intro V _ _ _ B U i k hi hk hki hom
  let Z := actualCoefficient460 Sum.inl (fanRawWord307 s) x
  let C := Z U
  let T := (Z (insert i U)).comap C.subtype
  let M := labelledContactTensor403 (fun j => Z {j}) B
  let N := M.comap (C.subtype.rTensor V)
  let O := fun j => (Z (insert j U)).comap C.subtype
  let d := finrank ℂ (Z (insert i U)) - finrank ℂ (Z (insert k (insert i U)))
  have hWidth (j : Fin r) (hj : j ∉ (↑U : Set (Fin r))) (hji : j ≠ i) :
      d ≤ finrank ℂ ((O j).map T.mkQ) := by
    have hsub : Z (insert j U) ≤ C := by
      change actualCoefficient460 _ _ _ (insert j U) ≤ _
      rw [actual_coefficient_insert482]
      exact inf_le_left
    have hT := actual_grade_transport486 C (Z (insert i U)) (Z (insert j U)) hsub
    change finrank ℂ ((O j).map T.mkQ) = _ at hT
    rw [hT]
    have hj' : j ∉ U := hj
    have hsi : j ∉ insert i U := fun h => (Finset.mem_insert.mp h).elim hji hj'
    have hsk : k ∉ insert i U := fun h => (Finset.mem_insert.mp h).elim hki hk
    have he := (hEx U i j hi hj').2
    change _ + finrank ℂ (Z (insert j (insert i U))) = finrank ℂ (Z (insert i U)) at he
    change finrank ℂ (Z (insert i U)) - finrank ℂ (Z (insert k (insert i U))) ≤ _
    have hcard : (insert k (insert i U)).card = (insert j (insert i U)).card := by
      rw [Finset.card_insert_of_notMem hsk,Finset.card_insert_of_notMem hsi]
    have heq := hSym _ _ hcard
    change finrank ℂ (Z (insert k (insert i U))) =
      finrank ℂ (Z (insert j (insert i U))) at heq
    rw [heq]
    exact (Nat.eq_sub_of_add_eq he).symm.le
  have hMem := actual_coefficient_pregrade485 Sum.inl (fanRawWord307 s) x B U
  exact actual_contact_grade_partition455 N T B (↑U : Set (Fin r)) i hi O d hom
    hWidth hMem.1 (fun j _ _ v w => hMem.2 j v w)

#print axioms actual_local_grade488
end RectangularH3.FortyEight.SmallWide
