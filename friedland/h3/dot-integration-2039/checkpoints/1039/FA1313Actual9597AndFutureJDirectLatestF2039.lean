import FA1313CurrentFPartialTrimFinal36_2039
import FA1313Old9597Compatible2039

/-! SOURCE ONLY exact reusable additional guarded row exclusion, preserving
the newest FA and FB residual scopes. No new geometry or candidate count. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

def ExcludeExactFA1313Rows2039 (B : Scope) (rows : List Nat) : Scope :=
  fun a b r => B a b r ∧ ¬(a=13 ∧ b=13 ∧ r ∈ rows)

theorem box193_excludeExactFA1313Rows2039
    {B : Scope} (rows : List Nat)
    (baseImpl : ∀ a b r, B a b r → PostDPFA2039 a b r)
    (covers : ∀ r, r ∈ rows → ExactGridRowCover2039 PostDPFA2039 ⟨13,13,r⟩) :
    Box193 B ↔ Box193 (ExcludeExactFA1313Rows2039 B rows) := by
  constructor
  · intro h a b r p
    exact h a b r p.1
  · intro h a b r p w q mixed one either any
    by_cases e : a=13 ∧ b=13 ∧ r ∈ rows
    · obtain ⟨ha,hb,hr⟩ := e
      subst a
      subst b
      exact covers r hr ⟨baseImpl 13 13 r p,w,q,mixed,one,either,any⟩
    · exact h a b r ⟨p,e⟩ w q mixed one either any

theorem finite1275_excludeExactFA1313Rows_from_current2039
    {B C : Scope} (current : finite1275 ↔ Box193 B ∧ Box193 C)
    (rows : List Nat)
    (baseImpl : ∀ a b r, B a b r → PostDPFA2039 a b r)
    (covers : ∀ r, r ∈ rows → ExactGridRowCover2039 PostDPFA2039 ⟨13,13,r⟩) :
    finite1275 ↔ Box193 (ExcludeExactFA1313Rows2039 B rows) ∧ Box193 C :=
  current.trans (and_congr (box193_excludeExactFA1313Rows2039 rows baseImpl covers) Iff.rfl)

theorem currentF36_properFA_subset2039 :
    ∀ a b r, PostDPFAMinus13211322And1313Partial36_2039 a b r → PostDPFA2039 a b r :=
  fun _ _ _ h => h.1.1.1

theorem currentF36_addExactFA1313Rows_from2039
    (rows : List Nat)
    (covers : ∀ r, r ∈ rows → ExactGridRowCover2039 PostDPFA2039 ⟨13,13,r⟩) :
    finite1275 ↔ Box193 (ExcludeExactFA1313Rows2039 PostDPFAMinus13211322And1313Partial36_2039 rows) ∧
      Box193 PostDPFBMinusRows1241251542039 :=
  finite1275_excludeExactFA1313Rows_from_current2039
    finite1275_postDP_rows124125154_width13211322_1313rows36_trim2039
    rows currentF36_properFA_subset2039 covers

#print axioms box193_excludeExactFA1313Rows2039
#print axioms finite1275_excludeExactFA1313Rows_from_current2039
#print axioms currentF36_properFA_subset2039
#print axioms currentF36_addExactFA1313Rows_from2039
end RectangularH3.DotFiniteNarrow2039

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem actual9597_covers2039 :
    ∀ r : Nat, r ∈ ([95,97] : List Nat) →
      ExactGridRowCover2039 PostDPFA2039 ⟨13,13,r⟩ := by
  intro r hr
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with h | h
  · subst r
    exact FA1313Old9597Compatible2039.cover952039
  · subst r
    exact FA1313Old9597Compatible2039.cover972039

/-- Exact generic latest F cut: no stale root, any actual current FA/FB scope,
with proof that its FA is a subset of the original PostDPFA. -/
theorem latestF_actual9597_trim2039
    {B C : Scope} (current : finite1275 ↔ Box193 B ∧ Box193 C)
    (baseImpl : ∀ a b r, B a b r → PostDPFA2039 a b r) :
    finite1275 ↔ Box193 (ExcludeExactFA1313Rows2039 B [95,97]) ∧ Box193 C :=
  finite1275_excludeExactFA1313Rows_from_current2039 current [95,97] baseImpl actual9597_covers2039

/-- Conditional future 93+96 only. Actual 95/97 can be reused at the same
latest F root; 93/96 remain explicit exact cover obligations until their
compatible producer modules actually accepted. -/
theorem actual9597_future9396_coversFrom2039
    (h93 : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,93⟩)
    (h96 : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,96⟩) :
    ∀ r : Nat, r ∈ ([93,95,96,97] : List Nat) →
      ExactGridRowCover2039 PostDPFA2039 ⟨13,13,r⟩ := by
  intro r hr
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with h | h | h | h
  · subst r
    exact h93
  · subst r
    exact FA1313Old9597Compatible2039.cover952039
  · subst r
    exact h96
  · subst r
    exact FA1313Old9597Compatible2039.cover972039

theorem latestF_actual9597_future9396_trimFrom2039
    {B C : Scope} (current : finite1275 ↔ Box193 B ∧ Box193 C)
    (baseImpl : ∀ a b r, B a b r → PostDPFA2039 a b r)
    (h93 : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,93⟩)
    (h96 : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,96⟩) :
    finite1275 ↔ Box193 (ExcludeExactFA1313Rows2039 B [93,95,96,97]) ∧ Box193 C :=
  finite1275_excludeExactFA1313Rows_from_current2039 current [93,95,96,97] baseImpl
    (actual9597_future9396_coversFrom2039 h93 h96)

/-- Three genuine future covers are explicit parameters, not treated as
unconditional cut. All five rows can be added to an actual supplied latest F. -/
theorem actual9597_future939496_coversFrom2039
    (h93 : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,93⟩)
    (h94 : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,94⟩)
    (h96 : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,96⟩) :
    ∀ r : Nat, r ∈ ([93,94,95,96,97] : List Nat) →
      ExactGridRowCover2039 PostDPFA2039 ⟨13,13,r⟩ := by
  intro r hr
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with h | h | h | h | h
  · subst r
    exact h93
  · subst r
    exact h94
  · subst r
    exact FA1313Old9597Compatible2039.cover952039
  · subst r
    exact h96
  · subst r
    exact FA1313Old9597Compatible2039.cover972039

theorem latestF_actual9597_future939496_trimFrom2039
    {B C : Scope} (current : finite1275 ↔ Box193 B ∧ Box193 C)
    (baseImpl : ∀ a b r, B a b r → PostDPFA2039 a b r)
    (h93 : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,93⟩)
    (h94 : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,94⟩)
    (h96 : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,96⟩) :
    finite1275 ↔ Box193 (ExcludeExactFA1313Rows2039 B [93,94,95,96,97]) ∧ Box193 C :=
  finite1275_excludeExactFA1313Rows_from_current2039 current [93,94,95,96,97] baseImpl
    (actual9597_future939496_coversFrom2039 h93 h94)

#print axioms actual9597_covers2039
#print axioms latestF_actual9597_trim2039
#print axioms actual9597_future9396_coversFrom2039
#print axioms latestF_actual9597_future9396_trimFrom2039
#print axioms actual9597_future939496_coversFrom2039
#print axioms latestF_actual9597_future939496_trimFrom2039
end RectangularH3.DotFiniteNarrow2039
