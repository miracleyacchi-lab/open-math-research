import X2HornerBasis0203
import X2LiteralCoefficient710203
import Mathlib.LinearAlgebra.StdBasis

/-! Feed the original finite basic-label coefficients to the (69)
velocity formula. The mass and extraction functionals share one actual
Horner basis tied to the original basic slopes. -/
namespace RectangularH3.X2

open scoped BigOperators

theorem actual_horner_moments_0203
    {k B V : Type*} [Field k] [Fintype B] [AddCommGroup V] [Module k V]
    (s : B → k) (hs : Function.Injective s) :
    ∃ d : ℕ → k, ∃ W : Fin (Fintype.card B) → B → k,
      ∀ (a' : Fin (Fintype.card B)), 0 < a'.val →
      (∑ j, W a' j) = 0 ∧
      ∀ (c : ℕ → V) l, l ≤ a'.val →
        (∑ j : B, (W a' j * s j ^ l) •
          (∑ i : Fin (Fintype.card B), basicHorner0203 d (Fintype.card B) i (s j) • c i.val)) =
           c (a'.val-l) := by
  classical
  obtain ⟨d,hpoly,hroots⟩ := basic_horner_original_roots_0203 s
  obtain ⟨C,hC⟩ := actual_horner_extractors_0203 d s hs
  let W : Fin (Fintype.card B) → B → k := fun a j => C a (Pi.single j 1)
  refine ⟨d,W,?_⟩
  intro a' ha
  let w := W a'
  change (∑ j, w j) = 0 ∧ _
  have hExpand (f : B → k) : (∑ j : B, f j • Pi.single j (1:k)) = f := by
    funext j
    simp [Pi.single_apply]
  have hread (f : B → k) : (∑ j : B, w j * f j) = C a' f := by
    conv_rhs => rw [← hExpand f]
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hp : 0 < Fintype.card B := Nat.zero_lt_of_lt a'.isLt
  have hm : (∑ j, w j) = 0 := by
    have h := hread (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    have hc := hC a' 0
    have hne : 0 ≠ a'.val := by omega
    simpa [basicHorner0203, hp, hornerPrefix0203,hne] using hc
  refine ⟨hm,?_⟩
  intro c l hl
  have hMom (i : Fin (Fintype.card B)) :
      (∑ j : B, w j * (s j ^ l * basicHorner0203 d (Fintype.card B) i (s j))) =
        if i.val+l = a'.val then 1 else 0 := by
    rw [hread]
    exact basic_horner_coefficient_shift_0203 d _ _ s hp hroots (C a') (hC a') l hl i
  let b : Fin (Fintype.card B) := ⟨a'.val-l,(Nat.sub_le _ _).trans_lt a'.isLt⟩
  have hb : b.val + l = a'.val := by dsimp [b]; omega
  have hf (i : Fin (Fintype.card B)) (hne : i ≠ b) : i.val+l ≠ a'.val := by
    intro he
    apply hne
    apply Fin.ext
    dsimp [b]
    omega
  calc
    _ = ∑ j : B, ∑ i : Fin (Fintype.card B),
        (w j * (s j ^ l * basicHorner0203 d (Fintype.card B) i (s j))) • c i.val := by
          simp only [Finset.smul_sum, smul_smul,mul_assoc]
          rfl
    _ = ∑ i : Fin (Fintype.card B),
        (∑ j : B, w j * (s j ^ l * basicHorner0203 d (Fintype.card B) i (s j))) • c i.val := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_smul]
    _ = c (a'.val-l) := by
          simp only [hMom]
          rw [Finset.sum_eq_single b (fun i _ hi => by rw [if_neg (hf i hi),zero_smul])
            (fun h => (h (Finset.mem_univ b)).elim),if_pos hb,one_smul]

theorem actual_literal_formula71_0203
    {k B V : Type*} [Field k] [Fintype B] [AddCommGroup V] [Module k V]
    (s : B → k) (hs : Function.Injective s) :
    ∃ d : ℕ → k, ∃ W : Fin (Fintype.card B) → B → k,
      ∀ (a' : Fin (Fintype.card B)), 3 ≤ a'.val →
      (∑ j, W a' j) = 0 ∧
      ∀ (c : ℕ → V) (t : k),
        let Y := fun j : B => ∑ i : Fin (Fintype.card B),
          basicHorner0203 d (Fintype.card B) i (s j) • c i.val
        (∑ j, (W a' j * quarticRatio0203 (s j) t) • Y j) =
          (t ^ 3 - 1) • c a'.val + t ^ 2 • c (a'.val-1) +
            t • c (a'.val-2) + c (a'.val-3) := by
  obtain ⟨d,W,h⟩ := actual_horner_moments_0203 (V:=V) s hs
  refine ⟨d,W,?_⟩
  intro a' ha
  obtain ⟨hm,hmom⟩ := h a' (by omega)
  refine ⟨hm,?_⟩
  intro c t
  apply literal_receiver_coefficient_71_0203
  · simpa using hmom c 0 (by omega)
  · simpa using hmom c 1 (by omega)
  · exact hmom c 2 (by omega)
  · exact hmom c 3 ha

#print axioms actual_literal_formula71_0203
#print axioms actual_horner_moments_0203
end RectangularH3.X2
