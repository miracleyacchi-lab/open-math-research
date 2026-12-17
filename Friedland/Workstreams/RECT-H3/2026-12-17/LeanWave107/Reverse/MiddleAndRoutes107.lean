import OfficialCore107
import ThirdGapRoute107

/-! A residual proof API, NOT an inhabitant of it. Every geometric output
is the actual official integer-grid witness at the actual critical rank.
A later case never has to cover a point already assigned to an earlier case.
All logical arrows used to assemble a proof go from local witnesses to
the official goal. The reverse implication is only a necessity check. -/
namespace RectangularH3.Backwards107
open EarlyTransport46

/-- The pinned three signatures of PaperInputs, verbatim. -/
structure Middle : Prop where
  smallLower : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 64 →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  smallUpper34 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  smallUpper35 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 35 ≤ b → b ≤ 64 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c

/-- A cap is only charged if the available third-gap proofs do not
automatically handle it. The third gap is c = L+3 = a+b+1. -/
structure Need (P : Scope) (a b c : Nat) : Prop where
  strict : Strict a b c
  active : P a b c
  cap : Cap P a b c
  third : c = a+b+1 → ThirdTail107 a b

/-- Common guards imposed before any of the width geometries. -/
structure Late (P : Scope) (a b c : Nat) : Prop extends Need P a b c where
  row : 13 ≤ a
  gap : L a b + 5 ≤ c
  cost : 3*b < deficit a b c

/-- Witnesses required *only* on the disjoint residual cells.  No full
PaperInputs, upper equality, lower generic-rank claim, or comparison
theorem occurs among the assumptions. -/
structure OpenCells (P : Scope) : Prop where
  firstAxes : ∀ {a b c}, Need P a b c → a ≤ 12 → Goal a b c
  early : ∀ {a b c}, Need P a b c → 13 ≤ a → c ≤ L a b + 4 → Goal a b c
  smallDeficit : ∀ {a b c}, Need P a b c → 13 ≤ a → L a b + 5 ≤ c →
    deficit a b c ≤ 3*b → Goal a b c
  largeFirst : ∀ {a b c}, Late P a b c → 48 ≤ a → Goal a b c
  smallWide : ∀ {a b c}, Late P a b c → a ≤ 24 → 65 ≤ b → Goal a b c
  outer : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → 400*a ≤ b → Goal a b c
  braid : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → 4*a ≤ b → b < 400*a →
    c ≤ L a b + b → Goal a b c
  projective : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → 4*a ≤ b → b < 400*a →
    L a b + b < c → Goal a b c
  centered : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    c + 6 ≤ 2*L a b → Goal a b c
  upper47 : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    2*L a b ≤ c + 5 → Goal a b c

private theorem dispatch {P : Scope} (m : Middle) (r : OpenCells P)
    {a b c : Nat} (h : Need P a b c) : Goal a b c := by
  by_cases hs : a ≤ 12
  · exact r.firstAxes h hs
  have ha : 13 ≤ a := by omega
  by_cases he : c ≤ L a b + 4
  · exact r.early h ha he
  have hg : L a b + 5 ≤ c := by omega
  by_cases hd : deficit a b c ≤ 3*b
  · exact r.smallDeficit h ha hg hd
  have ht : 3*b < deficit a b c := by omega
  have hl : Late P a b c := ⟨h,ha,hg,ht⟩
  by_cases hu : 48 ≤ a
  · exact r.largeFirst hl hu
  have h47 : a ≤ 47 := by omega
  by_cases h24 : a ≤ 24
  · by_cases hb : 65 ≤ b
    · exact r.smallWide hl h24 hb
    have h64 : b ≤ 64 := by omega
    apply grid_of_complex
    by_cases lo : c+6 ≤ 2*L a b
    · exact m.smallLower h.strict ha h24 h64 hg lo
    have hi : 2*L a b ≤ c+5 := by omega
    by_cases h34 : b ≤ 34
    · exact m.smallUpper34 h.strict ha h24 h34 hi ht
    exact m.smallUpper35 h.strict ha h24 (by omega) h64 hi ht
  have h25 : 25 ≤ a := by omega
  by_cases hw : 400*a ≤ b
  · exact r.outer hl h25 h47 hw
  by_cases hw' : 4*a ≤ b
  · by_cases hb : c ≤ L a b + b
    · exact r.braid hl h25 h47 hw' (by omega) hb
    exact r.projective hl h25 h47 hw' (by omega) (by omega)
  by_cases hb : c+6 ≤ 2*L a b
  · exact r.centered hl h25 h47 (by omega) hb
  exact r.upper47 hl h25 h47 (by omega) (by omega)

/-- Assembly uses only the three archived conclusions and the open cells.
In particular we do not assume that the whole third-gap theorem holds. -/
theorem all_of_cells {P : Scope} (m : Middle) (r : OpenCells P) : All P := by
  apply all_iff_ends.mpr
  intro a b c hs hp hc
  by_cases ht : c = a+b+1
  · subst c
    apply third_gap_except_tail107 hs.first hs.ordered₁
    intro htail
    exact dispatch m r ⟨hs,hp,hc,fun _ => htail⟩
  exact dispatch m r ⟨hs,hp,hc,fun e => (ht e).elim⟩

theorem cells_of_all {P : Scope} (h : All P) : OpenCells P := by
  constructor <;> intro a b c hclaim <;> intros <;>
    exact h a b c hclaim.strict hclaim.active

theorem official_iff_cells (m : Middle) : H3Exact ↔ OpenCells full := by
  rw [official_iff_ends, ← all_iff_ends]
  exact ⟨cells_of_all, all_of_cells m⟩

theorem child_iff_cells (m : Middle) : All child ↔ OpenCells child :=
  ⟨cells_of_all, all_of_cells m⟩

#print axioms all_of_cells
#print axioms official_iff_cells
#print axioms child_iff_cells
end RectangularH3.Backwards107
