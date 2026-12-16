import ResearchVerification.Friedland.RectH3.ExactTarget

/-! Common reductions in the completed RECT-H3 manuscript (406860f):
critical plateau arithmetic and third-axis projection. This module does
not require any of the case-specific geometric constructions. -/
namespace ResearchVerification.Friedland.RectH3.PlateauProjection

open scoped Nat BigOperators

def L (a b : ℕ) : ℕ := a+b-2

/-- Exactly the interval in the manuscript, with integer inequalities
first expressed without divisions. -/
theorem expected_eq_iff_budget {a b c r : ℕ}
    (hab : 2 ≤ a+b) (hc : 0 < c) (hr : 0 < r) (hsmall : r < a*b) :
    expected a b c = r ↔
      (r-1)*L a b < (a*b-r+1)*c ∧ (a*b-r)*c ≤ r*L a b := by
  let e := a*b-r
  have hsum : a*b = r+e := by
    dsimp [e]
    omega
  have hsum' : a*b = (r-1)+(e+1) := by omega
  have hden : a+b+c-2=L a b+c := by
    unfold L
    omega
  have hpos : 0 < L a b+c := by omega
  have hn₁ : a*b*c = c*r+c*e := by
    calc
      a*b*c = c*(a*b) := Nat.mul_comm _ _
      _ = c*(r+e) := congrArg (fun x : ℕ => c*x) hsum
      _ = _ := Nat.mul_add _ _ _
  have hn₂ : a*b*c = c*(r-1)+c*(e+1) := by
    calc
      a*b*c = c*(a*b) := Nat.mul_comm _ _
      _ = c*((r-1)+(e+1)) := congrArg (fun x : ℕ => c*x) hsum'
      _ = _ := Nat.mul_add _ _ _
  have hU : a*b*c ≤ (L a b+c)*r ↔ e*c ≤ r*L a b := by
    rw [hn₁, Nat.add_mul, Nat.mul_comm e c, Nat.mul_comm r (L a b)]
    omega
  have hV : (L a b+c)*(r-1) < a*b*c ↔ (r-1)*L a b < (e+1)*c := by
    rw [hn₂, Nat.add_mul, Nat.mul_comm (r-1) (L a b), Nat.mul_comm (e+1) c]
    omega
  have hlt : r-1 < a*b*c ⌈/⌉ (L a b+c) ↔ (L a b+c)*(r-1) < a*b*c := by
    rw [← not_le, ← not_le, ceilDiv_le_iff_le_mul hpos]
  have hq : expected a b c = r ↔
      expected a b c ≤ r ∧ r-1 < expected a b c := by omega
  rw [hq]
  unfold expected
  rw [hden, ceilDiv_le_iff_le_mul hpos, hlt, hU, hV]
  exact and_comm

/-- The two budget inequalities are precisely the integer plateau endpoints. -/
theorem expected_eq_iff_interval {a b c r : ℕ}
    (hab : 2 ≤ a+b) (hc : 0 < c) (hr : 0 < r) (hsmall : r < a*b) :
    expected a b c = r ↔
      ((r-1)*L a b)/(a*b-r+1)+1 ≤ c ∧
        c ≤ (r*L a b)/(a*b-r) := by
  have he : 0 < a*b-r := by omega
  have he' : 0 < a*b-r+1 := by omega
  rw [expected_eq_iff_budget hab hc hr hsmall]
  have low : ((r-1)*L a b)/(a*b-r+1)+1 ≤ c ↔
      (r-1)*L a b < (a*b-r+1)*c := by
    rw [show ((r-1)*L a b)/(a*b-r+1)+1 ≤ c ↔
      ((r-1)*L a b)/(a*b-r+1) < c by omega]
    rw [Nat.div_lt_iff_lt_mul he', Nat.mul_comm c (a*b-r+1)]
  have high : c ≤ (r*L a b)/(a*b-r) ↔ (a*b-r)*c ≤ r*L a b := by
    rw [Nat.le_div_iff_mul_le he, Nat.mul_comm c (a*b-r)]
  rw [low, high]

/-- The restriction uses the same factors in the first two axes and
restricts both the third factors and the third velocities. An arbitrary
target extends by zero, so no independent-column premise is introduced. -/
theorem project_third {a b c d r : ℕ} (hcd : d ≤ c)
    (h : ComplexWitness a b c r) : ComplexWitness a b d r := by
  classical
  obtain ⟨X,Y,Z,hspan⟩ := h
  let emb : Fin d ↪ Fin c := ⟨Fin.castLE hcd,fun i j e =>
    Fin.ext (congrArg (fun k : Fin c => k.val) e)⟩
  refine ⟨X,Y,fun t k => Z t (emb k),?_⟩
  intro T
  let Tfull : Fin a → Fin b → Fin c → ℂ :=
    fun i j => Function.extend emb (T i j) (fun _ => 0)
  obtain ⟨u,v,w,hw⟩ := hspan Tfull
  refine ⟨u,v,fun t k => w t (emb k),?_⟩
  intro i j k
  have he : Tfull i j (emb k) = T i j k :=
    emb.injective.extend_apply (T i j) (fun _ => 0) k
  simpa only [he] using hw i j (emb k)

/-- On a fixed critical-rank plateau one certificate suffices at its
largest third axis. The smaller coordinate grid is obtained afresh;
it does not inherit the larger grid bound. -/
theorem bounded_project_same_critical {a b c d : ℕ} (hcd : d ≤ c)
    (hsame : expected a b d = expected a b c)
    (h : BoundedWitness a b c (expected a b c)) :
    BoundedWitness a b d (expected a b d) := by
  rw [hsame]
  exact bounded_of_complex (project_third hcd (complex_of_bounded h))

#print axioms expected_eq_iff_budget
#print axioms expected_eq_iff_interval
#print axioms project_third
#print axioms bounded_project_same_critical

end ResearchVerification.Friedland.RectH3.PlateauProjection
