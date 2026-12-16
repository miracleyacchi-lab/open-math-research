import Early37Rates

/-! Low-memory composition: scanners carry their actual grid theorem.
A table that misses some proved keys is harmless; false positives are
excluded before the table enters the residual. -/
namespace RectangularH3.Middle37
open Middle29 Middle35 Middle35.Run Middle36.Census SplitBatch27.Upper35

structure Router where
  test : ℕ → ℕ → ℕ → Bool
  correct : ∀ a b c, Strict a b c → test a b c=true → GridSpan a b c (expected a b c)

namespace Router
variable (M N : Router) {a b c : ℕ}
def none : Router := ⟨fun _ _ _ => false,by intro _ _ _ _ h;cases h⟩

def fusion : Router where
  test a b c := M.test a b c || N.test a b c
  correct a b c h e := (Bool.or_eq_true _ _ |>.mp e).elim
    (M.correct a b c h) (N.correct a b c h)

def hit (a b c : ℕ) := check37 a b c || M.test a b c

theorem hit_grid (h : Strict a b c) (e : M.hit a b c=true) :
    GridSpan a b c (expected a b c) := by
  rw [hit,Bool.or_eq_true] at e
  exact e.elim (check37_grid h) (M.correct _ _ _ h)

def pending (a b : ℕ) :=
  (tailKeys a b).filter (fun d => !M.test a b (endFor a b d))

theorem pending_iff (hw : Wing a b) :
    DeficitEnds a b ↔ ∀ d ∈ M.pending a b, GridSpan a b (endFor a b d)
      (expected a b (endFor a b d)) := by
  rw [tail_iff hw]
  refine ⟨fun h d hd => h d (List.mem_filter.mp hd).1,?_⟩
  intro h d hd
  obtain ⟨_,⟨_,hb,hc,_,_,_,_⟩,_⟩ := entry.mp (List.mem_filter.mp hd).1
  cases e : M.test a b (endFor a b d) with
  | true => exact M.correct a b _ ⟨le_trans (by decide) hw.1,hw.2.2.1,hb,hc⟩ e
  | false => exact h d (List.mem_filter.mpr ⟨hd,by simp [e]⟩)

theorem official : H3Exact ↔
    ∀ a b c, Strict a b c → M.hit a b c=false → GridSpan a b c (expected a b c) := by
  refine exact_iff_grid.trans ⟨fun h a b c hs _ => h a b c hs,?_⟩
  intro h a b c hs
  cases e : M.hit a b c with
  | false => exact h a b c hs e
  | true => exact M.hit_grid hs e

def includes (a b c : ℕ) := Legacy a b c ∨ (Strict a b c ∧ M.hit a b c=true)

theorem includes_iff (hs : Strict a b c) :
    M.includes a b c ↔ M.hit a b c=true := by
  refine ⟨?_,fun h => .inr ⟨hs,h⟩⟩
  rintro (g|⟨_,h⟩)
  · simp only [hit,check37,covers_previous hs (.inl g),Bool.true_or]
  exact h

theorem exit_eq : Exit Legacy = Exit M.includes := by
  funext a b c
  apply propext
  constructor
  · exact fun h n => h (fun e => n (.inl e))
  intro h n
  by_cases g : Strict a b c ∧ M.hit a b c=true
  · exact M.hit_grid g.1 g.2
  exact h (fun w => w.elim n g)

theorem transport (F : Region → Prop) :
    (H3Exact ↔ F (Exit Legacy)) ↔ (H3Exact ↔ F (Exit M.includes)) := by
  rw [M.exit_eq]

#print axioms fusion
#print axioms hit_grid
#print axioms pending_iff
#print axioms official
#print axioms includes_iff
#print axioms exit_eq
#print axioms transport
end Router
end RectangularH3.Middle37
