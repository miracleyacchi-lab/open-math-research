import PlusInfinite
import PlusOfficial
namespace RectangularH3.U2Jan.Original
open Backwards107 Backwards107.YearEnd Reduction980 HalfBox Boundary
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000

def focus (a b c:ℕ) :=
  let t:=c-(a+b-2)
  extra a b c ∧ localGuard a b c ∧
    (Core a b t → ¬Edge a b t → High77.RoutedBand a b t)

theorem needed {a b c:ℕ} (le:a+b-2≤c) (bad:¬GridSpan a b c (expected a b c)) :
    focus a b c := by
  have z:=local_guard le bad
  refine ⟨extra_nec bad,z,?_⟩
  intro co ne
  have frac:=(z.2.2 co ne).1.2.1
  exact High77.realized co ne (by omega)

def sectionOf (D:Scope):Scope := fun a b c => P a b c ∧ focus a b c ∧ D a b c

theorem final_split : Claim ↔
    secondPort1113 (sectionOf bounded) ∧ secondPort1113 (sectionOf unbounded) := by
  constructor
  · intro h
    constructor <;> intro a b c st p <;> exact h st ⟨p.1.1,p.2⟩
  rintro ⟨u,v⟩ a b c st p cap edge f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 hard
  by_contra bad
  have gg:=needed (by unfold L at edge;omega : a+b-2≤c) bad
  rcases split st p.1 cap with e|e
  · exact bad (u st ⟨⟨p.1,gg,e⟩,p.2⟩ cap edge f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 hard)
  exact bad (v st ⟨⟨p.1,gg,e⟩,p.2⟩ cap edge f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 hard)

theorem scope_exact : (Claim ∧ finite1275) ↔
    ((secondPort1113 (sectionOf bounded) ∧ secondPort1113 (sectionOf unbounded)) ∧
     Box193 (PlusBoxes.rest A) ∧ Box193 (PlusBoxes.rest B)) :=
  and_congr final_split PlusBoxes.both

#print axioms final_split
#print axioms scope_exact
#print axioms PlusPell.strictly_more
#print axioms PlusPell.rank
#print axioms PlusPell.last
#print axioms High77.realized
#print axioms Repeat.Physical.table86
#print axioms Repeat.Physical.prescribed86
#print axioms Repeat.Physical.simultaneous
#print axioms Repeat.lemma810
#print axioms PlusBoxes.all4017
#print axioms PlusBoxes.both
#print axioms PlusPlane.sound
#print axioms PlusPlane.extends_check
#print axioms MultiFinite157.proved
#print axioms MultiFinite157.count
#print axioms MultiFinite157.exact_count
#print axioms MultiFinite157.min_volume
#print axioms MultiFinite157.first
#print axioms PublishedSplit.Plus.explicit_table
#print axioms PublishedSplit.Plus.remaining_three
#print axioms PublishedSplit.Plus.reduce
end RectangularH3.U2Jan.Original
