import SplitNested158
import SplitSelectedPivot155
import SplitSlotGlue154

/-! Literal readback for all three nonordinary SPLIT_LADDER row types
in one cyclic roster. The tail row uses the same two adjugate frames as
the polynomial receiver matrix, and never replaces its basis numerically. -/
namespace RectangularH3.SmallWide.Split158
open RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open Matrix
noncomputable section

variable {a b c r : ℕ} {M : Fin a → ℕ}
variable (roster : (Σ g, Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))

abbrev lab := cyclicPivotLabel97 roster
abbrev rawX := cyclicPivotFirst97 roster
abbrev rawFull := cyclicPivotFull97 roster next

theorem cyclic_pair_alignment (i : Fin a) (v : Fin (M i)) :
    let j := lab roster i
    let u := lab roster (next i)
    (∀ l, rawX roster (j l)=rawX roster (j v)) ∧
    (∀ l, rawFull roster next (j l)=rawFull roster next (j v)) ∧
    (∀ l, rawX roster (u l)=rawFull roster next (j v)) := by
  have h (g : Fin a) (l : Fin (M g)) : roster.symm (lab roster g l)=⟨g,l⟩ :=
    roster.symm_apply_apply _
  constructor <;> try constructor
  all_goals
    intro l
    simp only [rawX,rawFull,cyclicPivotFirst97,cyclicPivotFull97,h]

variable (D : SplitAddress a r) (y : ListOf r b) (z : ListOf r c)

abbrev sameRaw := splitActual (rawX roster) y z (rawFull roster next)
  D.center D.slope D.velocity

abbrev tailRoleFrom (i : Fin a) (v l : Fin (M i)) :=
  D.atTail (lab roster i v) (lab roster i l)

abbrev coreRoleFrom (i : Fin a) (v l : Fin (M i)) :=
  D.atCore (lab roster i v) (lab roster i l)

set_option linter.style.haveILetI false in
/-- Literal ordinary rows require no new parameter choice. -/
theorem literal_ordinary
    (F : ∀ g,Matrix (Fin b) (Fin (b-M g)) ℂ)
    (hF : ∀ g,QuotientSplit (Centered.AmbientCharge.labelRows y (lab roster g)) (F g))
    (honto : ∀ g,Function.Surjective (fun B : Fin (M (next.symm g)) → ℂ =>
      vecMul B (Centered.AmbientCharge.labelRows y (lab roster (next.symm g)) * F g)))
    (g : Fin a) (p : Fin r) :
    box (axis g) (y p) (z p) ∈ sameRaw roster next D y z := by
  letI : Fintype (CyclicPivotIndex97 M) := inferInstanceAs
    (Fintype (Σ g : Fin a, Fin (M g) × Fin (M g)))
  let s : Fin r → ℂ := fun i => i.val
  have hs : Function.Injective s := fun _ _ h => Fin.ext (Nat.cast_injective h)
  obtain ⟨_,_,h⟩ := cyclic_front_heads98 roster next y z s hs F hF honto
  exact D.literal_front (rawX roster) y z (rawFull roster next) s (cyclicPivotPlan97 roster next s hs) (h g p)

/-- Core pure row from one selected complementary determinant. -/
theorem literal_selected_core {d : ℕ} (i : Fin a) (v : Fin (M i))
    (H : Matrix (Fin b) (Fin (b-M (next i))) ℂ)
    (hH : QuotientSplit (labels y (lab roster (next i))) H)
    (E : Fin (b-M (next i)) ⊕ Fin d ≃ Fin (M i)) (sel : Fin d)
    (hdet : ((labels y (lab roster i)*H).submatrix (inPart E) id).det≠0)
    (t : ℕ) (V : Coords a) (hi : D.tail (lab roster i v)=none)
    (target : coreRoleFrom roster D i v (outPart E sel)=.core t V)
    (cover : ∀ l n U, coreRoleFrom roster D i v l=.core n U →
      n≤t → ∃ p, outPart E p=l) :
    box (if D.order (lab roster i v)<t then D.ink (lab roster i v) else V)
      (y (lab roster i (outPart E sel))) (z (lab roster i v)) ∈ sameRaw roster next D y z := by
  obtain ⟨ho,hf,hu⟩ := cyclic_pair_alignment roster next i v
  let j := lab roster i
  let p := j v
  let want : Fin d → ℂ := Pi.single sel 1
  let δ := ((labels y j*H).submatrix (inPart E) id).det
  let w : Fin (M i) → ℂ := δ⁻¹ • clearedDonor E (labels y j*H) want
  obtain ⟨hw,hval⟩ := donor_charge_from_selected_minor (rawX roster) y z (rawFull roster next)
    p j (lab roster (next i)) hu H hH E want hdet
  apply genuine_core_row y z D.center D.slope D.velocity (rawX roster) (rawFull roster next)
    (D.power_gt (D.packet p)) p j (D.ink p) V (coreRoleFrom roster D i v)
    ho hf w hw (D.core_eval p hi) (fun l => D.core_fit p (j l)) (outPart E sel) target
  · exact (hval sel).trans (Pi.single_eq_same sel 1)
  · intro l n U hrole hn hne
    obtain ⟨k,rfl⟩ := cover l n U hrole hn
    exact (hval k).trans (Pi.single_eq_of_ne (fun he => hne (congrArg (outPart E) he)) 1)

/-- Earlier-tail pure row from one selected complementary determinant. -/
theorem literal_selected_earlier {d : ℕ} (i : Fin a) (v : Fin (M i))
    (H : Matrix (Fin b) (Fin (b-M (next i))) ℂ)
    (hH : QuotientSplit (labels y (lab roster (next i))) H)
    (E : Fin (b-M (next i)) ⊕ Fin d ≃ Fin (M i)) (sel : Fin d)
    (hdet : ((labels y (lab roster i)*H).submatrix (inPart E) id).det≠0)
    (h t : ℕ) (U : Coords a) (hi : D.tail (lab roster i v)=some h) (hth : t<h)
    (target : tailRoleFrom roster D i v (outPart E sel)=.tail t U)
    (cover : ∀ l n V, tailRoleFrom roster D i v l=.tail n V →
      n≤t → ∃ p, outPart E p=l) :
    box U (y (lab roster i (outPart E sel))) (z (lab roster i v)) ∈ sameRaw roster next D y z := by
  obtain ⟨ho,hf,hu⟩ := cyclic_pair_alignment roster next i v
  let j := lab roster i
  let p := j v
  let want : Fin d → ℂ := Pi.single sel 1
  let δ := ((labels y j*H).submatrix (inPart E) id).det
  let w : Fin (M i) → ℂ := δ⁻¹ • clearedDonor E (labels y j*H) want
  have hP : 0<D.power (D.packet p) := lt_of_le_of_lt (Nat.zero_le _) (D.power_gt _)
  obtain ⟨hh0,hh⟩ := D.tail_bounds p h hi
  obtain ⟨hw,hval⟩ := donor_charge_from_selected_minor (rawX roster) y z (rawFull roster next)
    p j (lab roster (next i)) hu H hH E want hdet
  apply genuine_earlier_tail (rawX roster) y z (rawFull roster next) D.center D.slope D.velocity
    hP hh0 hh hth p j (D.ink p) U (tailRoleFrom roster D i v)
    ho hf w hw (D.tail_eval p h hi) (fun l => D.tail_fit p (j l) h hi) (outPart E sel) target
  · exact (hval sel).trans (Pi.single_eq_same sel 1)
  · intro l n V hrole hn hne
    obtain ⟨k,rfl⟩ := cover l n V hrole hn
    exact (hval k).trans (Pi.single_eq_of_ne (fun he => hne (congrArg (outPart E) he)) 1)

def isCore {a : ℕ} (role : TailRole a) : Bool :=
  match role with
  | .core _ _ => true
  | _ => false

theorem rawCoreMiddle_matches {m : ℕ} (j : Fin m → Fin r) (role : Fin m → TailRole a)
    (w : Fin m → ℂ) :
    rawCoreMiddle y j role w = vecMul w (coreRows (labels y j) (fun l => isCore (role l))) := by
  funext k
  simp only [rawCoreMiddle,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.vecMul,dotProduct]
  apply Finset.sum_congr rfl
  intro l _
  cases h : role l <;> simp [h,coreWeight,coreRows,isCore,labels]

/-- The unnormalized nested polynomial middle row is literally a
genuine tail core combination. This requires neither normalized
inverses nor a full-spark assumption. -/
theorem literal_nested_core {d h0 t K : ℕ} (i : Fin a) (v : Fin (M i))
    (H : Matrix (Fin b) (Fin (b-M (next i))) ℂ)
    (hH : QuotientSplit (labels y (lab roster (next i))) H)
    (E : Fin (b-M (next i)) ⊕ Fin d ≃ Fin (M i))
    (earlier : Fin h0 → Fin (M i)) (T : Fin h0 ⊕ Fin t ≃ Fin d) (want : Fin t → ℂ)
    (h : ℕ) (hi : D.tail (lab roster i v)=some h)
    (cover : ∀ l n V, tailRoleFrom roster D i v l=.tail n V → n<h → ∃ p, earlier p=l)
    (F : Matrix (Fin b) (Fin K) ℂ) :
    ∃ Y : Coords b, box (D.ink (lab roster i v)) Y (z (lab roster i v)) ∈ sameRaw roster next D y z ∧
      vecMul Y F =
        projectedNested E (labels y (lab roster i)) H F (fun l => isCore (tailRoleFrom roster D i v l))
          earlier T want := by
  obtain ⟨ho,hf,hu⟩ := cyclic_pair_alignment roster next i v
  let j := lab roster i
  let p := j v
  let Y := labels y j
  let w := nestedDonor E (Y*H) earlier T want
  let role := tailRoleFrom roster D i v
  have hw := from_kernel (rawX roster) y z (rawFull roster next) p j (lab roster (next i))
    hu H hH w (nestedDonor_killed E (Y*H) earlier T want)
  have hP : 0<D.power (D.packet p) := lt_of_le_of_lt (Nat.zero_le _) (D.power_gt _)
  obtain ⟨hh0,hh⟩ := D.tail_bounds p h hi
  have row := genuine_core_combination (rawX roster) y z (rawFull roster next)
    D.center D.slope D.velocity hP hh0 hh p j (D.ink p) role ho hf w hw
    (D.tail_eval p h hi) (fun l => D.tail_fit p (j l) h hi) (by
      intro l n V hrole hn
      obtain ⟨k,rfl⟩ := cover l n V hrole hn
      exact nestedDonor_earlier E (Y*H) earlier T want k)
  refine ⟨rawCoreMiddle y j role w,row,?_⟩
  rw [rawCoreMiddle_matches y j role w,vecMul_vecMul]
  rfl

#print axioms literal_selected_core
#print axioms literal_selected_earlier
#print axioms literal_nested_core
end
end RectangularH3.SmallWide.Split158
