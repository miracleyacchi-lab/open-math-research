import GapChecker78
namespace RectangularH3.U2Jan.Box78
open Backwards107 Backwards107.YearEnd Reduction980 HalfBox
open DotFiniteNarrow2039
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 25000
variable {a b c r:ℕ}
noncomputable def pairTest (a b r:ℕ) :=
  let c:=smallRankHigh0225 a b r
  byAxis a b c r || byAxis b a c r

theorem pair_exact (w:literalFiniteWindow0031 a b r) (ns:¬Half a b r) :
    pairTest a b r=true ↔ PlusBoxes.hits a b r=true := by
  have ex:=HalfBox.top w
  obtain ⟨_,ab,p,q,s,t,l,d⟩:=w
  have ha:6≤a:=by rcases t with h|h|h <;> omega
  unfold L at l
  exact both_axes ha (by omega) (by omega) d (by omega) ex ns

def part (S:Scope) : Scope := fun a b r => S a b r ∧ (Half a b r ∨ pairTest a b r=true)
def thin (S:Scope) : Scope := fun a b r => other S a b r ∧ pairTest a b r=false

theorem part_proved (S:Scope) : Box193 (part S) := by
  intro a b r h w q d t u v
  by_cases g:Half a b r
  · exact every_half a b r g w q d t u v
  exact PlusBoxes.yes w ((pair_exact w g).mp (h.2.resolve_left g))

theorem FA78 : Box193 (part A) := part_proved A
theorem FB78 : Box193 (part B) := part_proved B

theorem split78 (S:Scope) : Box193 S ↔ Box193 (thin S) := by
  refine ⟨fun e a b r h=>e a b r h.1.1,?_⟩
  intro e a b r h w q d t u v
  by_cases hh:Half a b r
  · exact every_half a b r hh w q d t u v
  cases eq:pairTest a b r with
  | false => exact e a b r ⟨⟨h,hh⟩,eq⟩ w q d t u v
  | true => exact part_proved S a b r ⟨h,.inr eq⟩ w q d t u v

theorem fab78 : finite1275 ↔ Box193 (thin A) ∧ Box193 (thin B) :=
  and_congr (split78 A) (split78 B)

#print axioms FA78
#print axioms FB78
#print axioms fab78
end RectangularH3.U2Jan.Box78

