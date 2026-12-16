import Target

/-!
# An explicit short-axis two-plane construction

For any b and k we construct b(k+1) actual rank-one labels spanning the
tangent ambient space of (2(k+1), b, b+k).  There are no incidence hypotheses,
rank samples, or matrix-elimination steps. The critical specialization k=1
covers the entire short-third branch with first axis four.
-/

namespace RectangularH3.ShortPlanes

open scoped BigOperators
noncomputable section

abbrev Slot (k : ℕ) := Option (Fin k)
abbrev Row (k : ℕ) := Slot k ⊕ Slot k
abbrev Last (b k : ℕ) := Fin b ⊕ Fin k
abbrev Label (b k : ℕ) := Fin b × Slot k

variable {b k : ℕ}

def slope (j : Fin b) : ℂ := (j.val : ℂ)

theorem slope_ne {j h : Fin b} (hne : h ≠ j) : slope h - slope j ≠ 0 :=
  sub_ne_zero.mpr (fun eq => hne (Fin.ext (Nat.cast_injective eq)))

/-- The first-axis factors are graphs of distinct scalar multiples of the
identity. The second-axis factors are basis vectors. -/
def x (t : Label b k) : Row k → ℂ
  | .inl s => if t.2 = s then 1 else 0
  | .inr s => if t.2 = s then slope t.1 else 0

def y (t : Label b k) (j : Fin b) : ℂ := if t.1 = j then 1 else 0

/-- Within group h the last-axis factors are e_h and e_h + e_l for the
extra coordinates l. -/
def z (t : Label b k) : Last b k → ℂ
  | .inl h => if t.1 = h then 1 else 0
  | .inr l => if t.2 = some l then 1 else 0

def expand (j : Fin b) (f : Last b k → ℂ) : Slot k → ℂ
  | none => f (.inl j) - ∑ l : Fin k, f (.inr l)
  | some l => f (.inr l)

theorem expand_spec (j : Fin b) (f : Last b k → ℂ)
    (hf : ∀ h : Fin b, h ≠ j → f (.inl h) = 0) (l : Last b k) :
    ∑ s : Slot k, expand j f s * z (j,s) l = f l := by
  cases l with
  | inl h =>
    by_cases eq : j = h
    · subst h
      rw [Fintype.sum_option]
      simp only [expand, z, ↓reduceIte, mul_one, sub_add_cancel]
    · simp [z, eq, hf h (Ne.symm eq)]
  | inr l =>
    rw [Fintype.sum_eq_single (some l)]
    · simp [expand,z]
    · intro s hs
      simp [z,hs]

abbrev Tensor (b k : ℕ) := Row k → Fin b → Last b k → ℂ

def diff (T : Tensor b k) (s : Slot k) (j : Fin b) (l : Last b k) : ℂ :=
  T (.inr s) j l - slope j * T (.inl s) j l

/-- At a last-axis coordinate h outside group j, only the label (h,s)
contributes to the corresponding projected second-arm entry. -/
def v (T : Tensor b k) (t : Label b k) (j : Fin b) : ℂ :=
  diff T t.2 j (.inl t.1) / (slope t.1 - slope j)

def middle (T : Tensor b k) : Tensor b k :=
  fun i j l => ∑ t : Label b k, x t i * (v T t j * z t l)

theorem middle_left (T : Tensor b k) (s : Slot k) (j h : Fin b) :
    middle T (.inl s) j (.inl h) = v T (h,s) j := by
  unfold middle
  rw [Fintype.sum_eq_single (h,s)]
  · simp [x,z]
  · rintro ⟨h',s'⟩ hne
    by_cases e : h' = h
    · subst h'
      have hne' : s' ≠ s := by intro he; exact hne (by rw [he])
      simp [x,hne']
    · simp [z,e]

theorem middle_right (T : Tensor b k) (s : Slot k) (j h : Fin b) :
    middle T (.inr s) j (.inl h) = slope h * v T (h,s) j := by
  unfold middle
  rw [Fintype.sum_eq_single (h,s)]
  · simp [x,z]
  · rintro ⟨h',s'⟩ hne
    by_cases e : h' = h
    · subst h'
      have hne' : s' ≠ s := by intro he; exact hne (by rw [he])
      simp [x,hne']
    · simp [z,e]

def residual (T : Tensor b k) : Tensor b k :=
  fun i j l => T i j l - middle T i j l

theorem projected_residual (T : Tensor b k) (s : Slot k) (j h : Fin b) (hne : h ≠ j) :
    diff (residual T) s j (.inl h) = 0 := by
  unfold diff residual
  rw [middle_left, middle_right]
  have hp : (slope h - slope j) * v T (h,s) j =
      T (.inr s) j (.inl h) - slope j * T (.inl s) j (.inl h) :=
    mul_div_cancel₀ _ (slope_ne hne)
  calc
    _ = (T (.inr s) j (.inl h) - slope j * T (.inl s) j (.inl h)) -
        (slope h - slope j) * v T (h,s) j := by ring
    _ = 0 := sub_eq_zero.mpr hp.symm

def u (T : Tensor b k) (t : Label b k) : Row k → ℂ
  | .inl _ => 0
  | .inr s => expand t.1 (diff (residual T) s t.1) t.2

def w (T : Tensor b k) (t : Label b k) (l : Last b k) : ℂ :=
  residual T (.inl t.2) t.1 l

theorem first_right (T : Tensor b k) (s : Slot k) (j : Fin b) (l : Last b k) :
    (∑ t : Label b k, u T t (.inr s) * (y t j * z t l)) =
      diff (residual T) s j l := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single j]
  · simpa only [u,y,↓reduceIte,one_mul] using
      expand_spec j (diff (residual T) s j) (projected_residual T s j) l
  · intro h hne
    simp [y,hne]

theorem last_left (T : Tensor b k) (s : Slot k) (j : Fin b) (l : Last b k) :
    (∑ t : Label b k, x t (.inl s) * (y t j * w T t l)) =
      residual T (.inl s) j l := by
  rw [Fintype.sum_eq_single (j,s)]
  · simp [x,y,w]
  · rintro ⟨h,q⟩ hne
    by_cases e : h = j
    · subst h
      have hne' : q ≠ s := by intro he; exact hne (by rw [he])
      simp [x,hne']
    · simp [y,e]

theorem last_right (T : Tensor b k) (s : Slot k) (j : Fin b) (l : Last b k) :
    (∑ t : Label b k, x t (.inr s) * (y t j * w T t l)) =
      slope j * residual T (.inl s) j l := by
  rw [Fintype.sum_eq_single (j,s)]
  · simp [x,y,w]
  · rintro ⟨h,q⟩ hne
    by_cases e : h = j
    · subst h
      have hne' : q ≠ s := by intro he; exact hne (by rw [he])
      simp [x,hne']
    · simp [y,e]

/-- Pointwise right inverse for the three genuine affine tangent arms. -/
theorem explicit_solution (T : Tensor b k) (i : Row k) (j : Fin b) (l : Last b k) :
    T i j l = ∑ t : Label b k, (u T t i * (y t j * z t l) +
      x t i * (v T t j * z t l) + x t i * (y t j * w T t l)) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  cases i with
  | inl s =>
    rw [last_left]
    simp only [u, zero_mul, Finset.sum_const_zero, zero_add, residual, middle]
    ring
  | inr s =>
    rw [first_right, last_right]
    unfold diff residual middle
    ring

/-- Reindex the explicit solution on Fin types in the official order. -/
theorem two_planes (b k : ℕ) :
    ComplexSpan (2*(k+1)) b (b+k) (b*(k+1)) := by
  let A : Row k ≃ Fin (2*(k+1)) := Fintype.equivFinOfCardEq (by
    simp [Row,Slot,two_mul])
  let C : Last b k ≃ Fin (b+k) := Fintype.equivFinOfCardEq (by simp [Last])
  let J : Label b k ≃ Fin (b*(k+1)) := Fintype.equivFinOfCardEq (by simp [Label,Slot])
  refine ⟨fun t i => x (J.symm t) (A.symm i), fun t j => y (J.symm t) j,
    fun t l => z (J.symm t) (C.symm l), ?_⟩
  intro T
  let F : Tensor b k := fun i j l => T (A i) j (C l)
  refine ⟨fun t i => u F (J.symm t) (A.symm i), fun t j => v F (J.symm t) j,
    fun t l => w F (J.symm t) (C.symm l), ?_⟩
  intro i j l
  rw [← Equiv.sum_comp J]
  simpa only [Equiv.symm_apply_apply, F, Equiv.apply_symm_apply] using
    explicit_solution F (A.symm i) j (C.symm l)

/-- At a=4, the critical rank at every short format (4,b,b+1) is 2b. -/
theorem four_expected (b : ℕ) (hb : 4 ≤ b) : expected 4 b (b+1) = b*2 := by
  have hd : 0 < 4+b+(b+1)-2 := by omega
  have den : 4+b+(b+1)-2 = 2*b+3 := by omega
  have hsu : b*2 = (b*2-1)+1 := by omega
  have eq : (2*b+3)*(b*2-1)+ (2*b+3) = (2*b+3)*(b*2) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, ← hsu]
  unfold expected
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul hd).2
    rw [den]
    have h : 4*b*(b+1)+2*b = (2*b+3)*(b*2) := by ring
    omega
  · by_contra! hlt
    have hu : 4*b*(b+1) ≤ (4+b+(b+1)-2)*(b*2-1) :=
      (ceilDiv_le_iff_le_mul hd).1 (by omega)
    rw [den] at hu
    have h : 4*b*(b+1)+2*b = (2*b+3)*(b*2) := by ring
    omega

theorem four_short (b c : ℕ) (hb : 4 ≤ b) (hc : b < c) (hs : c < L 4 b) :
    SpanAt 4 b c := by
  have he : c = b+1 := by unfold L at hs; omega
  subst c
  unfold SpanAt
  rw [four_expected b hb]
  exact two_planes b 1

theorem four_short_grid (b c : ℕ) (hb : 4 ≤ b) (hc : b < c) (hs : c < L 4 b) :
    GridSpan 4 b c (expected 4 b c) :=
  grid_of_complex (four_short b c hb hc hs)

#print axioms explicit_solution
#print axioms two_planes
#print axioms four_short
#print axioms four_short_grid

end
end RectangularH3.ShortPlanes
