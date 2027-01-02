import PlusLiteral
import U2Interface77
namespace RectangularH3.U2Jan.Original
open Backwards107 Backwards107.YearEnd Reduction980 HalfBox Boundary
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 14500000

def withBasis (D:Scope) : Scope := fun a b c =>
  let t:=c-(a+b-2)
  sectionOf D a b c ∧ (Core a b t → ¬Edge a b t → High77.SharedBand a b t)

theorem in_scope (D:Scope) (a b c:ℕ) :
    sectionOf D a b c ↔ withBasis D a b c := by
  refine ⟨fun h => ⟨h,?_⟩,fun h=>h.1⟩
  intro co ne
  have frac:=(h.2.1.2.1.2.2 co ne).1.2.1
  exact High77.shared_upper co ne (by omega)

theorem unchanged (D:Scope) :
    secondPort1113 (sectionOf D) ↔ secondPort1113 (withBasis D) := by
  have eq:sectionOf D=withBasis D := by
    funext a b c
    exact propext (in_scope D a b c)
  rw [eq]

theorem two_sides : Claim ↔
    secondPort1113 (withBasis bounded) ∧ secondPort1113 (withBasis unbounded) :=
  final_split.trans (and_congr (unchanged bounded) (unchanged unbounded))

theorem u2_fa_fb : (Claim ∧ finite1275) ↔
    ((secondPort1113 (withBasis bounded) ∧ secondPort1113 (withBasis unbounded)) ∧
     Box193 (PlusBoxes.rest A) ∧ Box193 (PlusBoxes.rest B)) :=
  and_congr two_sides PlusBoxes.both

#print axioms u2_fa_fb
#print axioms two_sides
#print axioms High77.same_rows
#print axioms High77.Assembly.exact_intersection
#print axioms High77.Assembly.changed_basis_required
#print axioms High77.obstruction_realized
#print axioms Repeat.Fill.Shared.Chart.reproject
#print axioms High77.transfer
#print axioms High77.shared_upper
#print axioms High77.shared8
#print axioms Literal4125.all4125
#print axioms PlusPell.strictly_more
#print axioms MultiFinite157.proved
#print axioms PublishedSplit.Plus.remaining_three
end RectangularH3.U2Jan.Original
