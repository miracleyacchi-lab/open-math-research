import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! V24 §8.28: the Horner truncations of the basic-point root
polynomial have an exact shift with one scalar correction. Reading a
high coefficient removes every correction, even across the terminal
H₀ polynomial that vanishes on the basic points. -/
namespace RectangularH3.X2

def hornerPrefix0203 {k : Type*} [Field k] (d : ℕ → k) (s : k) : ℕ → k
  | 0 => 1
  | n+1 => s * hornerPrefix0203 d s n + d (n+1)

def basicHorner0203 {k : Type*} [Field k] (d : ℕ → k) (p n : ℕ) (s : k) : k :=
  if n < p then hornerPrefix0203 d s n else 0

theorem basic_horner_step_0203 {k : Type*} [Field k] (d : ℕ → k)
    (p n : ℕ) (s : k) (hr : hornerPrefix0203 d s p = 0) :
    s * basicHorner0203 d p n s =
      basicHorner0203 d p (n+1) s - (if n < p then d (n+1) else 0) := by
  by_cases hn : n < p
  · by_cases hnp : n+1 < p
    · simp only [basicHorner0203, hn, hnp, if_true, hornerPrefix0203, add_sub_cancel_right]
    · have he : p = n+1 := by omega
      have ht : s * hornerPrefix0203 d s n + d (n+1) = 0 := by
        rw [he,hornerPrefix0203] at hr
        exact hr
      simp only [basicHorner0203,hn,hnp,if_true,if_false]
      linear_combination ht
  · have hnp : ¬ n+1 < p := by omega
    simp [basicHorner0203,hn,hnp]

theorem basic_horner_coefficient_shift_0203 {k B : Type*} [Field k]
    (d : ℕ → k) (p a : ℕ) (s : B → k) (hp : 0 < p)
    (hr : ∀ j, hornerPrefix0203 d (s j) p = 0)
    (C : (B → k) →ₗ[k] k)
    (hC : ∀ n, C (fun j => basicHorner0203 d p n (s j)) = if n = a then 1 else 0) :
    ∀ l ≤ a, ∀ n, C (fun j => s j ^ l * basicHorner0203 d p n (s j)) =
      if n+l = a then 1 else 0 := by
  intro l
  induction l with
  | zero =>
      intro h n
      simpa using hC n
  | succ l ih =>
      intro hl n
      let q : k := if n < p then d (n+1) else 0
      let u : B → k := fun j => s j ^ l * basicHorner0203 d p (n+1) (s j)
      let v : B → k := fun j => s j ^ l * basicHorner0203 d p 0 (s j)
      have he : (fun j => s j ^ (l+1) * basicHorner0203 d p n (s j)) = u - q • v := by
        funext j
        change _ = (s j ^ l * basicHorner0203 d p (n+1) (s j)) -
          q * (s j ^ l * basicHorner0203 d p 0 (s j))
        rw [pow_succ, mul_assoc, basic_horner_step_0203 d p n _ (hr j)]
        have hz : basicHorner0203 d p 0 (s j) = 1 := by
          simp [basicHorner0203,hp,hornerPrefix0203]
        rw [hz,mul_one,mul_sub,mul_comm (s j ^ l) q]
      rw [he, map_sub, map_smul]
      have hun : C u = (if n+1+l = a then 1 else 0) := ih (by omega) (n+1)
      have hv0 : C v = 0 := by
        have hh : C v = (if 0+l = a then 1 else 0) := ih (by omega) 0
        rw [hh,if_neg (by omega)]
      have hn : n+1+l = n+(l+1) := by omega
      rw [hun,hv0,smul_zero,sub_zero,hn]

#print axioms basic_horner_step_0203
#print axioms basic_horner_coefficient_shift_0203
end RectangularH3.X2
