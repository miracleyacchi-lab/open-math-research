import NearGenuineToken131
import EarlyPureCyclicAmbient98

/-! On the fixed common moment middle factors, prove the actual
quotient, Spark, and row-origin assertions for an arbitrary marked
zero-tail packet. Only the literal center/order/color addresses
remain as inputs, not free geometric coefficients or ranks. -/
namespace RectangularH3.SmallWide.Near132
open RectangularH3.SmallWide.Near131 RectangularH3.EarlyTransport46
open RectangularH3.Packet Matrix
noncomputable section

variable {a b c r p D : ℕ} {M : Fin a → ℕ}

/-- One genuine colored product at a requested receiver, with the
necessary coefficient pivots arising from the fixed moment rows.
This theorem is uniform in the third marks and keeps one common motion. -/
theorem moment_colored_product
    (roster : (Σ g, Fin (M g)) ≃ Fin r)
    (next : Equiv.Perm (Fin a)) (noFix : ∀ i, next i ≠ i)
    (bm : ∀ i, M i ≤ b) (i g : Fin a)
    (cat : Fin (p+1) ↪ Fin (M i)) (hp : D ≤ p)
    (balance : b-M (next i)+D = M i)
    (center : Fin r → ℂ) (order : Fin r → ℕ) (hord : Function.Injective order)
    (velocity : ListOf r a)
    (hcluster : ∀ v w, center (cyclicPivotLabel97 roster i (cat v)) =
      center (cyclicPivotLabel97 roster i (cat w)))
    (hsame : ∀ l v, center (cyclicPivotLabel97 roster i l) =
      center (cyclicPivotLabel97 roster i (cat v)) → l ∈ Set.range cat)
    (horder : StrictMono (fun v => order (cyclicPivotLabel97 roster i (cat v))))
    (v w : Fin (p+1)) (chosen : chooses D v.val w.val)
    (paint : ∀ t : Fin D, t.val = min v.val w.val →
      velocity (cyclicPivotLabel97 roster i (cat (Fin.castLE (show D ≤ p+1 by omega) t))) =
        axis g)
    (z : ListOf r c) :
    box (axis g) (fixedMomentMiddle98 r b (cyclicPivotLabel97 roster i (cat w)))
      (z (cyclicPivotLabel97 roster i (cat v))) ∈
      coreSpace (cyclicPivotFirst97 roster) (fixedMomentMiddle98 r b) z
        (cyclicPivotFull97 roster next) center order velocity := by
  let τ : Fin r → ℂ := fun j => (j.val : ℂ)
  have hτ : Function.Injective τ := fun _ _ he => Fin.ext (Nat.cast_injective he)
  let j := cyclicPivotLabel97 roster i
  let u := cyclicPivotLabel97 roster (next i)
  have hd (l : Fin (M (next i))) (k : Fin (M i)) : u l ≠ j k := by
    intro he
    exact noFix i (congrArg Sigma.fst (roster.injective he))
  obtain ⟨F,hF⟩ := moment_quotient_split97 (d:=b) τ hτ u (bm (next i))
  have hS := moment_projected_spark97 τ hτ u j hd (bm (next i)) F hF
  have he (g : Fin a) (l : Fin (M g)) :
      roster.symm (cyclicPivotLabel97 roster g l) = ⟨g,l⟩ :=
    roster.symm_apply_apply _
  have hown (l : Fin (M i)) (k : Fin (p+1)) :
      cyclicPivotFirst97 roster (j l) = cyclicPivotFirst97 roster (j (cat k)) := by
    change Pi.single (roster.symm (j l)).1 1 = Pi.single (roster.symm (j (cat k))).1 1
    simp only [j,he]
  have hfull (l : Fin (M i)) (k : Fin (p+1)) :
      cyclicPivotFull97 roster next (j l) = cyclicPivotFull97 roster next (j (cat k)) := by
    unfold cyclicPivotFull97
    simp only [j,he]
  have hu (l : Fin (M (next i))) (k : Fin (p+1)) :
      cyclicPivotFirst97 roster (u l) = cyclicPivotFull97 roster next (j (cat k)) := by
    unfold cyclicPivotFirst97 cyclicPivotFull97
    simp only [j,u,he]
  let color (t : Fin D) := velocity (j (cat (Fin.castLE (show D ≤ p+1 by omega) t)))
  obtain ⟨s,hs⟩ := (earliest_iff_chooses131 hp v w).mpr chosen
  have hh := colored_plain_genuine (cyclicPivotFirst97 roster) (fixedMomentMiddle98 r b) z
    (cyclicPivotFull97 roster next) center order velocity hord j u F hF hS balance cat hp
    hown hfull hu hcluster hsame horder color (fun _ => rfl) v s
  have hc : color (chosenToken131 hp v s) = axis g := by
    apply paint
    change min v.val (packetPick97 hp v s).val = min v.val w.val
    rw [hs]
  rwa [hs,hc] at hh

#print axioms moment_colored_product
end
end RectangularH3.SmallWide.Near132
