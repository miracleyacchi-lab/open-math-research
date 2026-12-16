import Early33Trim18
import Early35Run

/-! Low-memory composition interface for Early31Wing. In particular
compare `Older` with the right side of `official_iff_57`. The heavy
finite tables are not imported a second time. -/
namespace RectangularH3.Middle36.WingJoin
open Middle29 Middle29.Early Middle35.Run

theorem valid_after18 {a b c : ℕ} (hx : (a,b,c)∈after18) :
    Wing a b ∧ Strict a b c ∧ c≤L a b+4 := by
  have h := List.mem_of_mem_drop (i:=2) (l:=outstanding) (List.mem_filter.mp hx).1
  have he := List.all_eq_true.mp checked_valid _ h
  simp only [valid,decide_eq_true_eq] at he
  obtain ⟨ha,hu,hb,hb',hc,he',hz⟩ := he
  exact ⟨⟨ha,hu,hb,hb'⟩,⟨by omega,hb,hc,he'⟩,hz⟩

def unmarked := after18.filter (fun x => !check x.1 x.2.1 x.2.2)

theorem filter_iff : Roster32 after18 ↔ Roster32 unmarked := by
  constructor
  · intro h a b c hu
    exact h a b c (List.mem_filter.mp hu).1
  intro h a b c hx
  have hs := (valid_after18 hx).2.1
  cases e : check a b c with
  | true => exact check_grid hs e
  | false => exact h a b c (List.mem_filter.mpr ⟨hx,by simp [e]⟩)

def Older : Prop := Roster32 (outstanding.drop 2) ∧
  (∀ a b, Wing a b → DeficitEnds a b) ∧
  (∀ a b, ¬Wing a b → ∀ c, Strict a b c → GridSpan a b c (expected a b c))

def Current : Prop := Roster32 unmarked ∧
  (∀ a b, Wing a b → Last a b) ∧
  (∀ a b, ¬Wing a b → ∀ c, Strict a b c → check a b c=false →
    GridSpan a b c (expected a b c))

theorem reduce_wing : Older ↔ Current := by
  refine and_congr (after18_iff.trans filter_iff) (and_congr ?_ ?_)
  · exact ⟨fun h a b hw => last_iff.mp (h a b hw),
      fun h a b hw => last_iff.mpr (h a b hw)⟩
  refine ⟨fun h a b hw c hs _ => h a b hw c hs,?_⟩
  intro h a b hw c hs
  cases e : check a b c with
  | false => exact h a b hw c hs e
  | true => exact check_grid hs e

theorem update_wing : (H3Exact ↔ Older) ↔ (H3Exact ↔ Current) := by
  rw [reduce_wing]

theorem current_of_previous (old : H3Exact ↔ Older) :
    H3Exact ↔ Current := old.trans reduce_wing

theorem forward : H3Exact → Current := by
  intro h
  have p := exact_iff_grid.mp h
  refine ⟨fun a b c hx => p a b c (valid_after18 (List.mem_filter.mp hx).1).2.1,
    fun a b _ d _ _ hs _ _ _ _ => p a b _ hs,fun a b _ c hs _ => p a b c hs⟩

#print axioms valid_after18
#print axioms filter_iff
#print axioms reduce_wing
#print axioms current_of_previous
#print axioms forward
#eval ("retained after18 keys", unmarked.length)
#eval ("newly covered after18 keys", after18.filter (fun x => check x.1 x.2.1 x.2.2))
#eval ("short: check true?", [check 10 133 136, check 10 154 155,
  check 12 120 124, check 12 139 141])
end RectangularH3.Middle36.WingJoin
