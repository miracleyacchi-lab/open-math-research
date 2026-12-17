import EarlyLocalAmbientSeed98
import EarlyCyclicHeads98

namespace RectangularH3.EarlyTransport46

open Matrix Packet Centered.AmbientCharge

noncomputable section

def fixedMomentMiddle98 (r b : ℕ) : ListOf r b :=
  momentFactors97 (fun i : Fin r => (i.val : ℂ))

set_option linter.style.haveILetI false in
/-- Pure cyclic receiver glue with no residual-rank hypothesis.
The literal completed slot lists may repeat a third label in a slot but
must not give one original third label two different slots. The remaining
row hypothesis is exact pure-origin provenance for those original labels,
not a rank assumption. All intermediate raw minor witnesses are produced. -/
theorem grid_of_pure_cyclic_ambient98 {a b c r : ℕ}
    (M : Fin a → ℕ) (roster : (Σ g, Fin (M g)) ≃ Fin r)
    (next : Equiv.Perm (Fin a)) (noFix : ∀ g, next g ≠ g)
    (bm : ∀ g, M g ≤ b) (ct : ∀ g, M g + M (next.symm g) ≤ c)
    (cap : ∀ g, b ≤ M g + M (next.symm g))
    (center : Fin r → ℂ) (order : Fin r → ℕ) (hord : Function.Injective order)
    (velocity : ListOf r a)
    (mid eval : ∀ g, Fin (c-(M g+M (next.symm g))) × Fin (b-M g) → Fin r)
    (midInj : ∀ g h, Function.Injective (fun j => mid g (h,j)))
    (midExt : ∀ g i q, cyclicPivotLabel97 roster g i ≠ mid g q)
    (evalExt : ∀ g i q, cyclicThirdLabel97 roster next g i ≠ eval g q)
    (consistent : ∀ g i j, eval g i = eval g j → i.1 = j.1)
    (origin : ∀ (z : ListOf r c) g q, mid g q = eval g q ∨
      box (axis g) (fixedMomentMiddle98 r b (mid g q)) (z (eval g q)) ∈
        coreSpace (cyclicPivotFirst97 roster) (fixedMomentMiddle98 r b) z
          (cyclicPivotFull97 roster next) center order velocity) :
    GridSpan a b c r := by
  classical
  let own := cyclicPivotLabel97 roster
  let head := cyclicThirdLabel97 roster next
  let t := fun g => M g+M (next.symm g)
  let τ := fun i : Fin r => (i.val : ℂ)
  have hτ : Function.Injective τ := fun i j h => Fin.ext (Nat.cast_injective h)
  let y := fixedMomentMiddle98 r b
  let z₀ : ListOf r c := momentFactors97 τ
  have headInj (g : Fin a) : Function.Injective (head g) :=
    cyclic_third_labels_inj97 roster next noFix g
  choose F hF using (fun g => moment_quotient_split97 τ hτ (own g) (bm g))
  choose G hG using (fun g => moment_quotient_split97 τ hτ
    (⟨head g,headInj g⟩ : Fin (t g) ↪ Fin r) (ct g))
  have hF' : ∀ g, QuotientSplit (labelRows y (own g)) (F g) := hF
  have hG' : ∀ g, QuotientSplit (labelRows z₀ (head g)) (G g) := hG
  have honto (g : Fin a) : Function.Surjective (fun B : Fin (M (next.symm g)) → ℂ =>
        vecMul B (labelRows y (own (next.symm g)) * F g)) := by
    apply moment_full_pivot_onto97 τ hτ (own g) (own (next.symm g)) _ (cap g) (F g) (hF g)
    intro i j h
    have hh : g = next.symm g := congrArg Sigma.fst (roster.injective h)
    exact noFix g ((congrArg next hh).trans (next.apply_symm_apply g))
  let I (g : Fin a) := PureLocalRows98 (M g) (t g) (c-t g) (b-M g) b c
  let T (g : Fin a) : I g → RowKey r b c := pureReceiverKeys98 (own g) (head g) (mid g) (eval g)
  have hRank (g : Fin a) : ∃ z, Function.Surjective (block (T g) y z).mulVec := by
    have hm (h : Fin (c-t g)) : Function.Surjective
        (fun u => vecMul u (labelRows y (fun j => mid g (h,j)) * F g)) := by
      let inc : Fin (b-M g) ↪ Fin r := ⟨fun j => mid g (h,j),midInj g h⟩
      have spark : Spark (labelRows y inc * F g) :=
        moment_projected_spark97 τ hτ (own g) inc (fun i j => midExt g i (h,j)) (bm g) (F g) (hF g)
      have hI := spark (Function.Embedding.refl (Fin (b-M g)))
      exact Matrix.vecMul_surjective_iff_isUnit.mpr hI
    obtain ⟨z,_,hr⟩ := pure_receiver_ambient_seed98 g y z₀ (own g) (head g) (mid g) (eval g)
      (consistent g) (evalExt g) (F g) (G g) (hF' g) (hG' g) hm
    exact ⟨z,hr⟩
  let s := τ
  let f := cyclicPivotFull97 roster next
  let x := cyclicPivotFirst97 roster
  letI : Fintype (CyclicPivotIndex97 M) := inferInstanceAs
    (Fintype (Σ g : Fin a, Fin (M g) × Fin (M g)))
  let p := cyclicPivotPlan97 roster next s hτ
  apply grid_of_fixed_middle_literal_rows98 x y f center order velocity I T ?_ hRank
  intro z g j
  obtain ⟨hOwn,hHead,hOrd⟩ := cyclic_front_heads98 roster next y z s hτ F hF' honto
  have lift : front x y z f s p ≤ coreSpace x y z f center order velocity :=
    front_core x y z f center order velocity hord s p
  rcases j with ⟨i,j⟩ | ⟨i,j⟩ | q
  · exact lift (hOwn g i (axis j))
  · exact lift (hHead g i (axis j))
  · rcases origin z g q with heq | hcross
    · change box (axis g) (y (mid g q)) (z (eval g q)) ∈ _
      rw [heq]
      exact lift (hOrd g (eval g q))
    · exact hcross

#print axioms grid_of_pure_cyclic_ambient98
end
end RectangularH3.EarlyTransport46
