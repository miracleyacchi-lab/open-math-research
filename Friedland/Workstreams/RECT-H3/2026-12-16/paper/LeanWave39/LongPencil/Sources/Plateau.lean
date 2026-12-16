import Target

/-! Manuscript Lemma 4: the unchanged-rank projection step, and the
ceiling calculation at the inclusive endpoint. The boundary geometry is
not assumed or asserted here. -/

namespace RectangularH3

open scoped Nat BigOperators

theorem ceil_eq_iff {n d r : Nat} (hd : 0 < d) (hr : 0 < r) :
    n ⌈/⌉ d = r ↔ d * (r - 1) < n ∧ n ≤ d * r := by
  constructor
  · intro h
    constructor
    · by_contra! hle
      have : n ⌈/⌉ d ≤ r - 1 := (_root_.ceilDiv_le_iff_le_mul hd).2 hle
      omega
    · exact (_root_.ceilDiv_le_iff_le_mul hd).1 (le_of_eq h)
  · rintro ⟨hlo, hhi⟩
    have hu : n ⌈/⌉ d ≤ r := (_root_.ceilDiv_le_iff_le_mul hd).2 hhi
    by_contra hne
    have hh : n ⌈/⌉ d ≤ r - 1 := by omega
    have : n ≤ d * (r - 1) := (_root_.ceilDiv_le_iff_le_mul hd).1 hh
    omega

/-- Natural-number version of the interval inequalities, with denominators
cleared. In the manuscript E>0 then gives the closed interval by division. -/
theorem critical_plateau {a b c r : Nat} (h₁ : 2 ≤ a + b) (hr : 0 < r)
    (hmax : r ≤ a*b) (hd : 0 < L a b + c) :
    expected a b c = r ↔
      (r-1) * L a b < (a*b-r+1) * c ∧ (a*b-r) * c ≤ r * L a b := by
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hsplit₁ : a*b*c = (r-1)*c+(a*b-r+1)*c := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hsplit₂ : a*b*c = r*c+(a*b-r)*c := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hp₁ : (L a b+c)*(r-1) = (r-1)*L a b+(r-1)*c := by
    rw [Nat.mul_comm (L a b+c), Nat.mul_add]
  have hp₂ : (L a b+c)*r = r*L a b+r*c := by
    rw [Nat.mul_comm (L a b+c), Nat.mul_add]
  unfold expected
  rw [hden, ceil_eq_iff hd hr, hp₁, hp₂]
  constructor
  · rintro ⟨hlo,hhi⟩
    constructor
    · rw [hsplit₁] at hlo
      omega
    · rw [hsplit₂] at hhi
      omega
  · rintro ⟨hlo,hhi⟩
    constructor
    · rw [hsplit₁]
      omega
    · rw [hsplit₂]
      omega

/-- Coordinate projection suffices for the preserved-number-of-labels
argument; a general linear projection is not needed for this interface. -/
theorem span_project_last {a b c c' r : Nat} (hc : c' ≤ c)
    (h : ComplexSpan a b c r) : ComplexSpan a b c' r := by
  classical
  obtain ⟨x,y,z,hspan⟩ := h
  let emb : Fin c' → Fin c := Fin.castLE hc
  refine ⟨x, y, fun t k => z t (emb k), ?_⟩
  intro T
  let extended : Fin a → Fin b → Fin c → ℂ :=
    fun i j k => if hk : k.val < c' then T i j ⟨k.val,hk⟩ else 0
  obtain ⟨u,v,w,hw⟩ := hspan extended
  refine ⟨u,v,fun t k => w t (emb k), ?_⟩
  intro i j k
  simpa [extended,emb,k.isLt] using hw i j (emb k)

theorem grid_on_smaller_critical_plateau {a b c c' : Nat} (hc : c' ≤ c)
    (he : expected a b c' = expected a b c) (h : SpanAt a b c) :
    GridSpan a b c' (expected a b c') := by
  rw [he]
  exact grid_of_complex (span_project_last hc h)

/-- Arithmetic only: at the inclusive boundary the critical number of
labels is c+1. This is independent of the existence of a tangent witness. -/
theorem inclusive_expected {a b c : Nat} (ha : 4 ≤ a) (hb : a ≤ b)
    (hc : c = Upper a b) : expected a b c = c + 1 := by
  have hsplit : a*b = (a-1)*(b-1) + (a-1) + (b-1) + 1 := by
    calc
      a*b = ((a-1)+1)*((b-1)+1) := congrArg₂ (· * ·) (by omega) (by omega)
      _ = _ := by ring
  have hprod : a*b = L a b + c + 1 := by unfold L Upper at *; omega
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hd : 0 < L a b+c := by unfold L; omega
  have hcd : c ≤ L a b + c := Nat.le_add_left c (L a b)
  have hcpos : 0 < c := by
    rw [hc]
    unfold Upper
    exact Nat.mul_pos (by omega) (by omega)
  have hn : a*b*c = (L a b+c)*c+c := by rw [hprod, Nat.add_mul, Nat.one_mul]
  unfold expected
  rw [hden, ceil_eq_iff hd (by omega), Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, hn]
  constructor
  · omega
  · omega

#print axioms ceil_eq_iff
#print axioms critical_plateau
#print axioms span_project_last
#print axioms grid_on_smaller_critical_plateau
#print axioms inclusive_expected

end RectangularH3
