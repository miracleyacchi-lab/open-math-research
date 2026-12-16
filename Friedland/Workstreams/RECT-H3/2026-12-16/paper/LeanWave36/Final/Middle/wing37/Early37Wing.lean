import Early37Trim14
import Early37Indexed
import Early36Wing

/-! This composes with official_iff_57; the heavy preexisting interior
atlas is not reloaded. Separate scanners may be fused without replaying
either the interior or the new literal binary certificate. -/
namespace RectangularH3.Middle37.Router
open Middle29 Middle29.Early Middle36.WingJoin SplitBatch27.Upper35
variable (M : Router)

def early := after14.filter (fun x => !M.hit x.1 x.2.1 x.2.2)

theorem retained : Roster32 after14 ↔ Roster32 M.early := by
  refine ⟨fun h a b c hx => h a b c (List.mem_filter.mp hx).1,?_⟩
  intro h a b c hx
  have hs := (valid_after18 (a:=a) (b:=b) (c:=c) (List.mem_filter.mp hx).1).2.1
  cases e : M.hit a b c with
  | false => exact h a b c (List.mem_filter.mpr ⟨hx,by simp [e]⟩)
  | true => exact M.hit_grid hs e

def left : Prop := Roster32 M.early ∧
  (∀ a b, Wing a b → ∀ d ∈ M.pending a b,
    GridSpan a b (endFor a b d) (expected a b (endFor a b d))) ∧
  (∀ a b, ¬Wing a b → ∀ c, Strict a b c → M.hit a b c=false →
    GridSpan a b c (expected a b c))

theorem shrink : Older ↔ M.left := by
  refine and_congr (fiftyseven_to_fiftyfive.trans M.retained) (and_congr ?_ ?_)
  · exact ⟨fun h a b hw => (M.pending_iff hw).mp (h a b hw),
      fun h a b hw => (M.pending_iff hw).mpr (h a b hw)⟩
  refine ⟨fun h a b hw c hs _ => h a b hw c hs,?_⟩
  intro h a b hw c hs
  cases e : M.hit a b c with
  | false => exact h a b hw c hs e
  | true => exact M.hit_grid hs e

theorem assemble (old : H3Exact ↔ Older) : H3Exact ↔ M.left :=
  old.trans M.shrink

#print axioms retained
#print axioms shrink
#print axioms assemble
#eval ("additional hits among 55 by arithmetic", after14.filter (fun x => check37 x.1 x.2.1 x.2.2))
end RectangularH3.Middle37.Router
