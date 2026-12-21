import ThirdG8OrderedFibreReadback0027
import ThirdG8PhysicalDPBridge0027
import Mathlib.Data.List.OfFn

namespace RectangularH3.ThirdG9
open scoped BigOperators
variable {B : Type*} {s m : ℕ}

/-- The finite prefix sum grows by exactly the gain of the label being
visited, not the total number of indices in a donor block. -/
theorem g8_ordered_gain_successor0113 (selected : Fin m → Bool) (gain : Fin m → ℕ)
    (j : Fin m) :
    (∑ i : Fin m, if i.val < j.val+1 ∧ selected i then gain i else 0) =
    (∑ i : Fin m, if i.val < j.val ∧ selected i then gain i else 0) +
      if selected j then gain j else 0 := by
  classical
  have h (i : Fin m) :
      (if i.val < j.val+1 ∧ selected i then gain i else 0) =
        (if i.val < j.val ∧ selected i then gain i else 0) +
        if i=j then (if selected j then gain j else 0) else 0 := by
    by_cases he : i=j
    · subst i
      simp
    · have hne : i.val ≠ j.val := fun hh => he (Fin.ext hh)
      have hf : i.val < j.val+1 ↔ i.val < j.val := by omega
      simp [hf,he]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp

/-- Connect the abstract checked DP to one chronological original donor
fibre, using a real guarded charge equality and a real old-span cap for
the improved/selected branch. These three hypotheses refer to the same
u/v roster and same coefficient tape; no per-block specialisation occurs. -/
theorem g8_same_fibre_dp_lower0113 {K P : Type*} [Field K] [Fintype P]
    (part : ℕ → B) (sel : ℕ → Prop) (b : B)
    (e : Fin m ≃ {i : Fin s // part i.val=b})
    (he : StrictMono fun j => (e j).val)
    (u v : Fin s → P → K) (cost : Fin s → ℕ)
    (hOld : ∀ i : Fin m,
      g8ActualPrefixRank2342 part sel u v (e i).val ≤ Fintype.card P)
    (hSelected : ∀ i : Fin m, sel (e i).val.val →
      g8ActualPrefixRank2342 part sel u v (e i).val +
        g8ActualGain2342 part sel u v (e i).val ≤ Fintype.card P)
    (hCharge : ∀ i : Fin m,
      cost (e i).val =
        g8PhysicalCharge2342 (Fintype.card P)
          (g8ActualPrefixRank2342 part sel u v (e i).val)
          (g8ActualGain2342 part sel u v (e i).val)) :
    letI := Classical.propDecidable
    g8RankDP0027 (List.ofFn fun i : Fin m => decide (sel (e i).val.val)) (Fintype.card P)
      ≤ ∑ i : Fin m, cost (e i).val := by
  classical
  let selected (i : Fin m) := decide (sel (e i).val.val)
  let gain (i : Fin m) := g8ActualGain2342 part sel u v (e i).val
  let step (i : Fin m) : G8DPStep0027 := ⟨selected i,gain i,cost (e i).val⟩
  let steps := List.ofFn step
  let p (k : ℕ) : ℕ := ∑ i : Fin m, if i.val < k ∧ selected i then gain i else 0
  have hp0 : p 0=0 := by simp [p]
  have hp (i : Fin m) : p i.val = g8ActualPrefixRank2342 part sel u v (e i).val := by
    simp only [p,selected,decide_eq_true_eq,gain,← Fin.lt_def]
    rw [g8_original_prefix_to_same_fibre0027 part sel b e he u v i]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j < i ∧ sel (e j).val.val <;> simp [h]
  have hLen : steps.length = m := List.length_ofFn
  have hBook := g8_dp_le_literal_readback0027 (Fintype.card P) steps p hp0 (by
    intro j
    let i : Fin m := ⟨j.val, hLen ▸ j.isLt⟩
    have hs : steps[j.val] = step i := by
      simp [steps,i]
    rw [hs]
    change p i.val ≤ Fintype.card P ∧ gain i ≤ 2 ∧
      (selected i = true → p i.val + gain i ≤ Fintype.card P) ∧
      cost (e i).val = g8PhysicalCharge2342 (Fintype.card P) (p i.val) (gain i) ∧
      p (i.val+1) = p i.val + if selected i then gain i else 0
    rw [hp i]
    refine ⟨hOld i, ?_, ?_, hCharge i, ?_⟩
    · dsimp [gain,g8ActualGain2342]; split_ifs <;> omega
    · intro hh
      exact hSelected i (of_decide_eq_true hh)
    · rw [← hp i]
      exact g8_ordered_gain_successor0113 selected gain i)
  simpa [steps,step,List.map_ofFn,List.sum_ofFn,selected,Function.comp_def] using hBook

#print axioms g8_ordered_gain_successor0113
#print axioms g8_same_fibre_dp_lower0113
end RectangularH3.ThirdG9
