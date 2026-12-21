import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-! The original color paths in V24 §8.41 have at most two edges.
This computation gives T³ = I for each such complete path with its
actual diagonal root assignments and arbitrary scaled edge weights.
It does not assert that a color decomposition of the full rotation has
already been constructed. -/
namespace RectangularH3.X2

theorem cube_roots_pair_sum_0245 {K : Type*} [Field K] {a b : K}
    (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) (hab : a ≠ b) :
    a^2+a*b+b^2=0 := by
  have he : (a-b)*(a^2+a*b+b^2)=0 := by
    calc _ = a^3-b^3 := by ring
         _ = 0 := by rw [ha,hb,sub_self]
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hab)

theorem cube_roots_triple_sum_0245 {K : Type*} [Field K] {a b c : K}
    (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) (hc : c ^ 3 = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    a+b+c=0 := by
  have h₁ := cube_roots_pair_sum_0245 ha hb hab
  have h₂ := cube_roots_pair_sum_0245 ha hc hac
  have he : (b-c)*(a+b+c)=0 := by
    calc _ = (a^2+a*b+b^2)-(a^2+a*c+c^2) := by ring
         _ = 0 := by rw [h₁,h₂,sub_self]
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hbc)

def cubicColorPathStep0245 {K : Type*} [Field K] (a b c p q : K) (X : K×K×K) :
    K×K×K := (a*X.1, p*X.1+b*X.2.1, q*X.2.1+c*X.2.2)

theorem cubic_color_path_three_0245 {K : Type*} [Field K]
    (a b c p q : K) (ha : a^3=1) (hb : b^3=1) (hc : c^3=1)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (X : K×K×K) :
    cubicColorPathStep0245 a b c p q
      (cubicColorPathStep0245 a b c p q (cubicColorPathStep0245 a b c p q X)) = X := by
  apply Prod.ext
  · change a*(a*(a*X.1))=X.1
    calc _ = a^3*X.1 := by ring
         _ = _ := by rw [ha,one_mul]
  · apply Prod.ext
    · calc
        _ = p*X.1*(a^2+a*b+b^2)+b^3*X.2.1 := by simp only [cubicColorPathStep0245]; ring
        _ = _ := by rw [cube_roots_pair_sum_0245 ha hb hab,hb,mul_zero,zero_add,one_mul]
    · calc
        _ = p*q*X.1*(a+b+c)+q*X.2.1*(b^2+b*c+c^2)+c^3*X.2.2 := by
          simp only [cubicColorPathStep0245]; ring
        _ = _ := by
          rw [cube_roots_triple_sum_0245 ha hb hc hab hac hbc,
            cube_roots_pair_sum_0245 hb hc hbc,hc,mul_zero,mul_zero,zero_add,zero_add,one_mul]

def cubicColorPairStep0245 {K : Type*} [Field K] (a b p : K) (X : K×K) :
    K×K := (a*X.1,p*X.1+b*X.2)

theorem cubic_color_path_two_0245 {K : Type*} [Field K]
    (a b p : K) (ha : a^3=1) (hb : b^3=1) (hab : a≠b) (X : K×K) :
    cubicColorPairStep0245 a b p
      (cubicColorPairStep0245 a b p (cubicColorPairStep0245 a b p X)) = X := by
  apply Prod.ext
  · change a*(a*(a*X.1))=X.1
    calc _ = a^3*X.1 := by ring
         _ = _ := by rw [ha,one_mul]
  · calc
      _ = p*X.1*(a^2+a*b+b^2)+b^3*X.2 := by simp only [cubicColorPairStep0245]; ring
      _ = _ := by rw [cube_roots_pair_sum_0245 ha hb hab,hb,mul_zero,zero_add,one_mul]

#print axioms cubic_color_path_three_0245
#print axioms cubic_color_path_two_0245
end RectangularH3.X2
