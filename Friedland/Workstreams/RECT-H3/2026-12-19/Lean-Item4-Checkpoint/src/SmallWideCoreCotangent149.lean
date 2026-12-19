import ContactColumns
import Mathlib.Data.Fintype.Sigma

/-! CORE_FANS §1, ordered block equations on one direct-sum chart.
The first-factor variation appears only in the diagonal test; all
second-factor target variations remain unrestricted. -/
namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators
noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k : ℕ}

abbrev Col149 (n : G → ℕ) := (g : G) × Fin (n g)
abbrev Label149 (R : G → ℕ) := (g : G) × Fin (R g)
abbrev Out149 (q : G → ℕ) := (g : G) × Fin (q g)

structure Blocks149 (n q R : G → ℕ) (p : ℕ) where
  x : Label149 R → Fin p → ℂ
  y : ∀ g, Fin (R g) → Fin (n g) → ℂ
  F : ∀ g, Fin p → Fin (n g) → Fin (q g) → ℂ

def Blocks149.globalY (D : Blocks149 n q R p) (l : Label149 R) (j : Col149 n) : ℂ :=
  if h : l.1 = j.1 then D.y l.1 l.2 (h.symm ▸ j.2) else 0

def Blocks149.globalF (D : Blocks149 n q R p) (i : Fin p) (j : Col149 n) (d : Out149 q) : ℂ :=
  if h : d.1 = j.1 then D.F j.1 i j.2 (h ▸ d.2) else 0

omit [Fintype G] in
@[simp] theorem globalY_same149 (D : Blocks149 n q R p) (g : G) (l : Fin (R g)) (j : Fin (n g)) :
    D.globalY ⟨g,l⟩ ⟨g,j⟩ = D.y g l j := by simp [Blocks149.globalY]

omit [Fintype G] in
@[simp] theorem globalF_same149 (D : Blocks149 n q R p) (g : G) (i : Fin p)
    (j : Fin (n g)) (d : Fin (q g)) :
    D.globalF i ⟨g,j⟩ ⟨g,d⟩ = D.F g i j d := by simp [Blocks149.globalF]

def rowSum149 (D : Blocks149 n q R p) (β : Label149 R → Out149 q → ℂ)
    (i : Fin p) (u : Col149 n) (d : Out149 q) : ℂ :=
  ∑ l, (D.x l i * D.globalY l u) * β l d

def sourceSum149 (D : Blocks149 n q R p) (β : Label149 R → Out149 q → ℂ)
    (g : G) (i : Fin p) (u : Fin (n g)) (d : Out149 q) : ℂ :=
  ∑ l, (D.x ⟨g,l⟩ i * D.y g l u) * β ⟨g,l⟩ d

theorem rowSum_source149 (D : Blocks149 n q R p) (β : Label149 R → Out149 q → ℂ)
    (g : G) (i : Fin p) (u : Fin (n g)) (d : Out149 q) :
    rowSum149 D β i ⟨g,u⟩ d = sourceSum149 D β g i u d := by
  unfold rowSum149 sourceSum149
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_single g ?_ ?_ |>.trans ?_
  · intro j _ hj
    simp [Blocks149.globalY,hj]
  · simp
  · simp

def LiteralCotangent149 (D : Blocks149 n q R p) (k : ℕ) (β : Label149 R → Out149 q → ℂ) : Prop :=
  (∀ i : Fin p, k ≤ i.val → ∀ u d, rowSum149 D β i u d = 0) ∧
  (∀ i : Fin p, i.val < k → ∀ u j, ∑ d, rowSum149 D β i u d * D.globalF i j d = 0) ∧
  (∀ l j, ∑ d, β l d * (∑ i, D.x l i * D.globalF i j d) = 0) ∧
  (∀ l i, ∑ d, β l d * (∑ j, D.globalY l j * D.globalF i j d) = 0)

/-- Exactly the split equations of CORE_FANS. Each pair of distinct
physical labels g,h retains its own ordered rectangle. -/
def OrderedCotangent149 (D : Blocks149 n q R p) (k : ℕ) (g h : G)
    (B : Fin (R g) → Fin (q h) → ℂ) : Prop :=
  (∀ i : Fin p, k ≤ i.val → ∀ u d,
    ∑ l, (D.x ⟨g,l⟩ i * D.y g l u) * B l d = 0) ∧
  (∀ i : Fin p, i.val < k → ∀ u j,
    ∑ d, (∑ l, (D.x ⟨g,l⟩ i * D.y g l u) * B l d) * D.F h i j d = 0) ∧
  (∀ l j, ∑ d, B l d * (∑ i, D.x ⟨g,l⟩ i * D.F h i j d) = 0) ∧
  (∀ he : g = h, ∀ l i, ∑ d, B l d * (∑ j, D.y g l j * D.F h i (he ▸ j) d) = 0)

theorem literal_ordered149 (D : Blocks149 n q R p) (β : Label149 R → Out149 q → ℂ)
    (hc : LiteralCotangent149 D k β) (g h : G) :
    OrderedCotangent149 D k g h (fun l d => β ⟨g,l⟩ ⟨h,d⟩) := by
  rcases hc with ⟨h0,h1,h2,h3⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi u d
    simpa only [rowSum_source149,sourceSum149] using h0 i hi ⟨g,u⟩ ⟨h,d⟩
  · intro i hi u j
    have hh := h1 i hi ⟨g,u⟩ ⟨h,j⟩
    rw [Fintype.sum_sigma,Finset.sum_eq_single h] at hh
    · simpa only [globalF_same149,rowSum_source149,sourceSum149] using hh
    · intro s _ hsh
      simp [Blocks149.globalF,hsh]
    · simp
  · intro l j
    have hh := h2 ⟨g,l⟩ ⟨h,j⟩
    rw [Fintype.sum_sigma,Finset.sum_eq_single h] at hh
    · simpa only [globalF_same149] using hh
    · intro s _ hsh
      simp [Blocks149.globalF,hsh]
    · simp
  · rintro rfl l i
    have hh := h3 ⟨g,l⟩ i
    have he (d : Out149 q) :
        (∑ j, D.globalY ⟨g,l⟩ j * D.globalF i j d) =
          ∑ j : Fin (n g), D.y g l j * D.globalF i ⟨g,j⟩ d := by
      rw [Fintype.sum_sigma,Finset.sum_eq_single g]
      · simp
      · intro s _ hsg
        simp [Blocks149.globalY,Ne.symm hsg]
      · simp
    simp_rw [he] at hh
    rw [Fintype.sum_sigma,Finset.sum_eq_single g] at hh
    · simpa only [globalF_same149] using hh
    · intro s _ hsg
      simp [Blocks149.globalF,hsg]
    · simp

theorem whole_cotangent_zero_of_ordered149 (D : Blocks149 n q R p)
    (h : ∀ g h (B : Fin (R g) → Fin (q h) → ℂ), OrderedCotangent149 D k g h B → B = 0)
    (β : Label149 R → Out149 q → ℂ) (hb : LiteralCotangent149 D k β) : β = 0 := by
  funext l d
  obtain ⟨g,l⟩ := l
  obtain ⟨j,d⟩ := d
  exact congrFun (congrFun (h g j _ (literal_ordered149 D β hb g j)) l) d

#print axioms literal_ordered149
#print axioms whole_cotangent_zero_of_ordered149
end
end RectangularH3.FortyEight.SmallWide
