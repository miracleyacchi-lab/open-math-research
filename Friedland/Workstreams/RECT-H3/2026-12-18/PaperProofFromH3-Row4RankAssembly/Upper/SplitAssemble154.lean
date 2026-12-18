import SplitReceiverLift154
import EarlyCyclicHeads98

/-! Top assembly for paired NEAR12 on one marked family.  Both
quotient matrices refer to its actual raw head rows, and all receiver
spans refer to the SAME middle and third marks.  Local witnesses for
different choices of marks are intentionally not sufficient here. -/
namespace RectangularH3.SmallWide.Split154
open RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split153 RectangularH3.EarlyTransport46
open Matrix Centered.AmbientCharge
noncomputable section

variable {a b c r : ℕ} {M : Fin a → ℕ}

set_option linter.style.haveILetI false in
theorem grid_of_split_cyclic_projection
    (roster : (Σ g, Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (D : SplitAddress a r) (y : ListOf r b) (z : ListOf r c)
    (F : ∀ g, Matrix (Fin b) (Fin (b-M g)) ℂ)
    (G : ∀ g, Matrix (Fin c) (Fin (c-(M g+M (next.symm g)))) ℂ)
    (hF : ∀ g, QuotientSplit (labelRows y (cyclicPivotLabel97 roster g)) (F g))
    (hG : ∀ g, QuotientSplit (labelRows z (cyclicThirdLabel97 roster next g)) (G g))
    (honto : ∀ g, Function.Surjective (fun B : Fin (M (next.symm g)) → ℂ =>
      vecMul B (labelRows y (cyclicPivotLabel97 roster (next.symm g)) * F g)))
    (T : Fin a → Type*) (Y : ∀ g,T g → Coords b) (Z : ∀ g,T g → Coords c)
    (hrow : ∀ g j, box (axis g) (Y g j) (Z g j) ∈
      splitActual (cyclicPivotFirst97 roster) y z (cyclicPivotFull97 roster next)
        D.center D.slope D.velocity)
    (hspan : ∀ g, Submodule.span ℂ
      (Set.range (fun j : T g => pair (vecMul (Y g j) (F g)) (vecMul (Z g j) (G g))))=⊤) :
    GridSpan a b c r := by
  letI : Fintype (CyclicPivotIndex97 M) := inferInstanceAs
    (Fintype (Σ g : Fin a, Fin (M g) × Fin (M g)))
  let s : Fin r → ℂ := fun i => i.val
  have hs : Function.Injective s := fun _ _ h => Fin.ext (Nat.cast_injective h)
  let x := cyclicPivotFirst97 roster
  let f := cyclicPivotFull97 roster next
  let Q := splitActual x y z f D.center D.slope D.velocity
  let p := cyclicPivotPlan97 roster next s hs
  obtain ⟨own,head,_⟩ := cyclic_front_heads98 roster next y z s hs F hF honto
  have front_le : front x y z f s p ≤ Q := D.literal_front x y z f s p
  apply grid_of_splitActual x y z f D.center D.slope D.velocity
  change Q = ⊤
  apply all_boxes Q
  intro g
  have hFk (v : Coords b) (hv : vecMul v (F g)=0) (w : Coords c) :
      box (axis g) v w ∈ Q := by
    obtain ⟨u,hu⟩ := ((hF g).exact v).mp hv
    rw [vecMul_labelRows] at hu
    rw [← hu]
    change middleBox (axis g) w (∑ j, u j • y (cyclicPivotLabel97 roster g j)) ∈ Q
    simp only [map_sum,map_smul]
    exact Q.sum_mem fun j _ => Q.smul_mem _ (front_le (own g j w))
  have hGk (w : Coords c) (hw : vecMul w (G g)=0) (v : Coords b) :
      box (axis g) v w ∈ Q := by
    obtain ⟨u,hu⟩ := ((hG g).exact w).mp hw
    rw [vecMul_labelRows] at hu
    rw [← hu]
    change thirdBox (axis g) v (∑ j, u j • z (cyclicThirdLabel97 roster next g j)) ∈ Q
    simp only [map_sum,map_smul]
    exact Q.sum_mem fun j _ => Q.smul_mem _ (front_le (head g j v))
  exact receiver_of_full_projection Q (axis g) (F g) (G g) hFk hGk
    (hF g).lifted (hG g).lifted (Y g) (Z g) (hrow g) (hspan g)

#print axioms grid_of_split_cyclic_projection
end
end RectangularH3.SmallWide.Split154
