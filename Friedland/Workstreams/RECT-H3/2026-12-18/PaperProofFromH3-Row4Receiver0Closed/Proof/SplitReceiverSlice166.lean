import SplitCommon154
import SplitReadback158

namespace RectangularH3.SmallWide.Split166
open Matrix RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.EarlyTransport46 RectangularH3.Centered.AmbientCharge
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158
noncomputable section

variable {a b c r : ℕ} {M : Fin a → ℕ}

set_option linter.style.haveILetI false in
/-- The exact front heads at one receiver use only that receiver's
middle quotient and the one incoming map into it. No full-spark or
surjectivity assumption on any other receiver enters. -/
theorem cyclic_front_heads_at
    (roster : (Σ g,Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (y : ListOf r b) (z : ListOf r c) (g : Fin a)
    (s : Fin r → ℂ) (hs : Function.Injective s)
    (F : Matrix (Fin b) (Fin (b-M g)) ℂ)
    (hF : QuotientSplit (labelRows y (cyclicPivotLabel97 roster g)) F)
    (honto : Function.Surjective (fun B : Fin (M (next.symm g)) → ℂ =>
      vecMul B (labelRows y (cyclicPivotLabel97 roster (next.symm g)) * F))) :
    letI : Fintype (CyclicPivotIndex97 M) := inferInstanceAs
      (Fintype (Σ g : Fin a, Fin (M g) × Fin (M g)))
    let A := front (cyclicPivotFirst97 roster) y z (cyclicPivotFull97 roster next) s
      (cyclicPivotPlan97 roster next s hs)
    (∀ i w, box (axis g) (y (cyclicPivotLabel97 roster g i)) w ∈ A) ∧
    (∀ i v, box (axis g) v (z (cyclicThirdLabel97 roster next g i)) ∈ A) := by
  letI : Fintype (CyclicPivotIndex97 M) := inferInstanceAs
    (Fintype (Σ g : Fin a,Fin (M g) × Fin (M g)))
  let x := cyclicPivotFirst97 roster
  let f := cyclicPivotFull97 roster next
  let p := cyclicPivotPlan97 roster next s hs
  let A := front x y z f s p
  have hown (i : Fin (M g)) : x (cyclicPivotLabel97 roster g i) = axis g := by
    change Pi.single (roster.symm (roster ⟨g,i⟩)).1 1=axis g
    rw [roster.symm_apply_apply,axis_eq_single98]
  have hone (i : Fin (M (next.symm g))) :
      f (cyclicPivotLabel97 roster (next.symm g) i)=axis g := by
    change Pi.single (next (roster.symm (roster ⟨next.symm g,i⟩)).1) 1=axis g
    rw [roster.symm_apply_apply,next.apply_symm_apply,axis_eq_single98]
  refine ⟨?_,?_⟩
  · intro i w
    rw [← hown i]
    exact (le_sup_left : tangentRows x y z ≤ A) (last_mem x y z _ w)
  · intro i v
    let q := (finSumFinEquiv (m:=M g) (n:=M (next.symm g))).symm i
    have hq : cyclicThirdLabel97 roster next g i =
        Sum.elim (cyclicPivotLabel97 roster g) (cyclicPivotLabel97 roster (next.symm g)) q := rfl
    rw [hq]
    cases q with
    | inl j =>
      change box (axis g) v (z (cyclicPivotLabel97 roster g j)) ∈ A
      rw [← hown j]
      exact (le_sup_left : tangentRows x y z ≤ A) (middle_mem x y z _ v)
    | inr j =>
      rw [axis_eq_single98]
      exact incoming_arm_of_onto x y z f s p g (cyclicPivotLabel97 roster (next.symm g) j)
        (cyclicPivotLabel97 roster g) (fun i => (hown i).trans (axis_eq_single98 g))
        (fun k => ⟨next.symm g,j,k⟩) (fun _ => rfl)
        ((hone j).trans (axis_eq_single98 g)) F hF honto v

set_option linter.style.haveILetI false in
/-- One actual `ReceiverReady` certificate recovers every physical
product on the corresponding receiver axis, on the very same raw
point. It makes no assertion about any other axis or about GridSpan. -/
theorem receiver_ready_boxes
    (roster : (Σ g,Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (D : SplitAddress a r) (y : ListOf r b) (z : ListOf r c) (g : Fin a)
    (W : ReceiverReady roster next D y z g) :
    ∀ v w, box (axis g) v w ∈ sameRaw roster next D y z := by
  letI : Fintype (CyclicPivotIndex97 M) := inferInstanceAs
    (Fintype (Σ g : Fin a,Fin (M g) × Fin (M g)))
  let s : Fin r → ℂ := fun i => i.val
  have hs : Function.Injective s := fun _ _ h => Fin.ext (Nat.cast_injective h)
  let x := cyclicPivotFirst97 roster
  let f := cyclicPivotFull97 roster next
  let Q := sameRaw roster next D y z
  let p := cyclicPivotPlan97 roster next s hs
  obtain ⟨own,head⟩ := cyclic_front_heads_at roster next y z g s hs W.F W.middle W.incoming
  have front_le : front x y z f s p ≤ Q := D.literal_front x y z f s p
  have hFk (v : Coords b) (hv : vecMul v W.F=0) (w : Coords c) :
      box (axis g) v w ∈ Q := by
    obtain ⟨u,hu⟩ := (W.middle.exact v).mp hv
    rw [vecMul_labelRows] at hu
    rw [← hu]
    change middleBox (axis g) w (∑ j, u j • y (cyclicPivotLabel97 roster g j)) ∈ Q
    simp only [map_sum,map_smul]
    exact Q.sum_mem fun j _ => Q.smul_mem _ (front_le (own j w))
  have hGk (w : Coords c) (hw : vecMul w W.G=0) (v : Coords b) :
      box (axis g) v w ∈ Q := by
    obtain ⟨u,hu⟩ := (W.third.exact w).mp hw
    rw [vecMul_labelRows] at hu
    rw [← hu]
    change thirdBox (axis g) v (∑ j, u j • z (cyclicThirdLabel97 roster next g j)) ∈ Q
    simp only [map_sum,map_smul]
    exact Q.sum_mem fun j _ => Q.smul_mem _ (front_le (head j v))
  exact receiver_of_full_projection Q (axis g) W.F W.G hFk hGk
    W.middle.lifted W.third.lifted W.Y W.Z W.origins W.projected

/-- The linear subspace of all ambient tensors supported on one fixed
first coordinate is contained in the same physical tangent-limit space. -/
theorem receiver_ready_slice
    (roster : (Σ g,Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (D : SplitAddress a r) (y : ListOf r b) (z : ListOf r c) (g : Fin a)
    (W : ReceiverReady roster next D y z g)
    (u : Flat b c) :
    (fun t : Fin a × Fin b × Fin c => axis g t.1 * u t.2) ∈
      sameRaw roster next D y z := by
  let Q := sameRaw roster next D y z
  have he : (fun t : Fin a × Fin b × Fin c => axis g t.1 * u t.2) =
      ∑ j : Fin b, box (axis g) (axis j) (fun k => u (j,k)) := by
    funext t
    simp [Finset.sum_apply,box,axis,ite_mul,mul_ite]
  rw [he]
  exact Q.sum_mem fun j _ => receiver_ready_boxes roster next D y z g W (axis j) _

/-- An intrinsic support formulation of the previous complete slice
statement. No decomposability assumption on the supplied tensor. -/
theorem receiver_ready_supported_tensor
    (roster : (Σ g,Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (D : SplitAddress a r) (y : ListOf r b) (z : ListOf r c) (g : Fin a)
    (W : ReceiverReady roster next D y z g)
    (u : Ambient a b c) (h : ∀ t : Fin a × Fin b × Fin c,t.1≠g → u t=0) :
    u∈sameRaw roster next D y z := by
  have he : u=(fun t : Fin a × Fin b × Fin c => axis g t.1 * u (g,t.2)) := by
    funext t
    rcases t with ⟨i,j,k⟩
    by_cases hi : i=g
    · subst i
      simp [axis]
    · rw [h (i,j,k) hi]
      simp [axis,Ne.symm hi]
  rw [he]
  exact receiver_ready_slice roster next D y z g W (fun p => u (g,p))

#print axioms cyclic_front_heads_at
#print axioms receiver_ready_boxes
#print axioms receiver_ready_slice
#print axioms receiver_ready_supported_tensor
end
end RectangularH3.SmallWide.Split166
