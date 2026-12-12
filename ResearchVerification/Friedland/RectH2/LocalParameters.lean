import ResearchVerification.Friedland.RectH2.ExactTarget

/-! Paper §§1,5,6: signed dimension quantities. Integer subtraction is
intentional, so a negative slack or a dense-right case cannot be hidden
by truncated subtraction of natural numbers. -/
namespace ResearchVerification.Friedland.RectH2.LocalParameters

def leftU (b q : ℕ) : ℤ := 2*(b:ℤ)-q
def leftL (b q : ℕ) : ℤ := (q:ℤ)-b
def leftK (b q : ℕ) : ℤ := leftL b q-leftU b q
def rightV (T p : ℕ) : ℤ := 2*(T:ℤ)-p
def rightR (T p : ℕ) : ℤ := (p:ℤ)-T
def rightJ (T p : ℕ) : ℤ := rightV T p-rightR T p
def slack (b T q p : ℕ) : ℤ :=
  (q:ℤ)*T+(p:ℤ)*((b:ℤ)+1)-3*(b:ℤ)*T
def A (b q : ℕ) : ℤ := leftU b q
def G (b q : ℕ) : ℤ := leftK b q-A b q
def B (T p : ℕ) : ℤ := rightR T p
def D (T p : ℕ) : ℤ := rightJ T p-B T p
def a0 (b q : ℕ) : ℤ := A b q-G b q
def c0 (T p : ℕ) : ℤ := B T p-D T p

theorem signed_identities (b T q p : ℕ) :
    (q:ℤ)=5*A b q+2*G b q ∧
    (b:ℤ)=3*A b q+G b q ∧
    (p:ℤ)=4*B T p+D T p ∧
    (T:ℤ)=3*B T p+D T p ∧
    A b q*D T p-G b q*B T p=(p:ℤ)-slack b T q p := by
  simp only [A, G, B, D, leftK, leftL, leftU, rightJ, rightR, rightV, slack]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- All left-hand conditions and the original owner and slack budget
established for EACH of the two narrow-strip blocks. -/
structure NarrowChart (b T q p : ℕ) : Prop where
  width_pos : 0 < T
  owners_gt : T < p
  owners_le : p ≤ q
  slack_nonneg : 0 ≤ slack b T q p
  left_pos : 0 < leftU b q
  left_small : leftU b q < leftL b q
  left_floor_zero : leftU b q < leftK b q
  positive_G : 0 < G b q
  positive_a0 : 0 < a0 b q
  three_a0 : 3*a0 b q ≤ G b q
  free_labels : a0 b q ≤ (q:ℤ)-p

/-- These are the four disjoint arithmetic branches of paper §6.
No claim of actual geometric rank is made by these definitions. -/
def DenseRight (T p : ℕ) : Prop := rightV T p ≤ rightR T p
def UnequalFloor (T p : ℕ) : Prop :=
  0 < rightJ T p ∧ rightJ T p ≤ rightR T p
def Aligned (T p : ℕ) : Prop :=
  0 < rightR T p ∧ rightR T p < rightJ T p ∧ B T p ≤ D T p
def Unbalanced (T p : ℕ) : Prop :=
  0 < rightR T p ∧ rightR T p < rightJ T p ∧
    0 < D T p ∧ D T p < B T p

theorem classify {b T q p : ℕ} (h : NarrowChart b T q p) :
    DenseRight T p ∨ UnequalFloor T p ∨ Aligned T p ∨ Unbalanced T p := by
  have hp : (T:ℤ) < (p:ℤ) := by exact_mod_cast h.owners_gt
  have hR : 0 < rightR T p := by
    unfold rightR
    linarith
  by_cases hd : DenseRight T p
  · exact Or.inl hd
  have hJ : 0 < rightJ T p := by
    unfold DenseRight at hd
    unfold rightJ
    exact sub_pos.mpr (lt_of_not_ge hd)
  by_cases he : rightJ T p ≤ rightR T p
  · exact Or.inr (Or.inl ⟨hJ,he⟩)
  have hf : rightR T p < rightJ T p := lt_of_not_ge he
  by_cases ha : B T p ≤ D T p
  · exact Or.inr (Or.inr (Or.inl ⟨hR,hf,ha⟩))
  have hD : 0 < D T p := by
    unfold D B
    exact sub_pos.mpr hf
  exact Or.inr (Or.inr (Or.inr ⟨hR,hf,hD,lt_of_not_ge ha⟩))

/-- Explicit label capacity used in paper §5: a0 donors fit the
2G-A available left interpolation slots. -/
theorem joint_capacity {b T q p : ℕ} (h : NarrowChart b T q p) :
    A b q ≤ 2*G b q ∧
    2*a0 b q ≤ 2*G b q-A b q ∧ a0 b q ≤ (q:ℤ)-p := by
  have h₁ := h.three_a0
  have h₂ := h.positive_a0
  unfold a0 at h₁ h₂ ⊢
  exact ⟨by linarith,by linarith,h.free_labels⟩

#print axioms signed_identities
#print axioms classify
#print axioms joint_capacity
end ResearchVerification.Friedland.RectH2.LocalParameters
