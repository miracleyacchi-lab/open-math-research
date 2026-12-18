import SplitReadback158
import SplitTailShortcut159
import SplitFixedFrame160

namespace RectangularH3.SmallWide.Split161
open RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split160
open Matrix
noncomputable section

variable {a b c r : ℕ} {M : Fin a → ℕ}

/-- An actual tail combination can use a row of a single fixed donor
frame, restricted to its real packet's core. Every earlier label is
accounted for by a zero free coordinate. No second adjugate is needed. -/
theorem literal_fixed_core {d : ℕ}
    (roster : (Σ g,Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (D : SplitAddress a r) (y : ListOf r b) (z : ListOf r c)
    (i : Fin a) (v : Fin (M i))
    (H : Matrix (Fin b) (Fin (b-M (next i))) ℂ)
    (hH : QuotientSplit (labels y (lab roster (next i))) H)
    (E : Fin (b-M (next i)) ⊕ Fin d ≃ Fin (M i)) (s : Fin d)
    (h w : ℕ) (htail : D.tail (lab roster i v)=some h)
    (mask : ∀ l, isCore (tailRoleFrom roster D i v l)=decide (l.val<w))
    (cover : ∀ l n V, tailRoleFrom roster D i v l=.tail n V → n<h →
      ∃ j : Fin d, outPart E j=l ∧ j≠s) :
    box (D.ink (lab roster i v))
      (vecMul (coreMask w (donorFrame E (labels y (lab roster i)*H) s)) (labels y (lab roster i)))
      (z (lab roster i v)) ∈ sameRaw roster next D y z := by
  obtain ⟨ho,hf,hu⟩ := cyclic_pair_alignment roster next i v
  let A := labels y (lab roster i)*H
  let u := donorFrame E A s
  let p := lab roster i v
  have hkill : vecMul u A = 0 := clearedDonor_killed E A (Pi.single s 1)
  have hcharge := from_kernel (rawX roster) y z (rawFull roster next) p
    (lab roster i) (lab roster (next i)) hu H hH u hkill
  obtain ⟨hh0,hh⟩ := D.tail_bounds p h htail
  have hP : 0<D.power (D.packet p) := lt_of_le_of_lt (Nat.zero_le _) (D.power_gt _)
  have hrow := genuine_core_combination (rawX roster) y z (rawFull roster next)
    D.center D.slope D.velocity hP hh0 hh p (lab roster i) (D.ink p)
    (tailRoleFrom roster D i v) ho hf u hcharge (D.tail_eval p h htail)
    (fun l => D.tail_fit p (lab roster i l) h htail) (by
      intro l n V hr hn
      obtain ⟨j,rfl,hj⟩ := cover l n V hr hn
      change clearedDonor E A (Pi.single s 1) (outPart E j)=0
      rw [clearedDonor_values,Pi.single_eq_of_ne hj,mul_zero])
  have he : vecMul (coreMask w u) (labels y (lab roster i)) =
      rawCoreMiddle y (lab roster i) (tailRoleFrom roster D i v) u := by
    rw [rawCoreMiddle_matches]
    funext j
    simp only [Matrix.vecMul,dotProduct]
    apply Finset.sum_congr rfl
    intro l _
    change (if l.val<w then u l else 0) * labels y (lab roster i) l j =
      u l * (if isCore (tailRoleFrom roster D i v l) then labels y (lab roster i) l j else 0)
    rw [mask]
    by_cases hlt : l.val<w <;> simp [hlt]
  rw [he]
  exact hrow

#print axioms literal_fixed_core
end
end RectangularH3.SmallWide.Split161
