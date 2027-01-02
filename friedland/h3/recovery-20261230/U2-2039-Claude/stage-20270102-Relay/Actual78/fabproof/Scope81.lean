import Scope80
import U2Final81
namespace RectangularH3.U2Jan.Original
open Backwards107 Backwards107.YearEnd Reduction980 HalfBox Boundary
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 14500000

def scope81 (D:Scope) : Scope := fun a b c =>
  let t:=c-(a+b-2)
  sectionOf D a b c ∧ (a,b,c)∉Tables79.paid ∧
    (Core a b t → ¬Edge a b t → High77.AtAll81 a b t)

theorem port81 (D:Scope) : secondPort1113 (sectionOf D) ↔ secondPort1113 (scope81 D) := by
  constructor
  · intro g a b c st p
    exact g st ⟨p.1.1,p.2⟩
  intro g a b c st p cap edge f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 hard
  by_cases hit:(a,b,c)∈Tables79.paid
  · exact (Tables79.covered hit).2
  refine g st ⟨⟨p.1,hit,?_⟩,p.2⟩ cap edge f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 hard
  intro co ne
  have frac:=(p.1.2.1.2.1.2.2 co ne).1.2.1
  exact High77.atAll81 co ne (by omega)

theorem u2_exact81 : Claim ↔
    secondPort1113 (scope81 bounded) ∧ secondPort1113 (scope81 unbounded) :=
  final_split.trans (and_congr (port81 bounded) (port81 unbounded))

theorem scope_exact81 : (Claim ∧ finite1275) ↔
    ((secondPort1113 (scope81 bounded) ∧ secondPort1113 (scope81 unbounded)) ∧
      Box193 (Box78.thin A) ∧ Box193 (Box78.thin B)) :=
  and_congr u2_exact81 Box78.fab78

#print axioms u2_exact81
#print axioms scope_exact81
#print axioms High77.atAll81
#print axioms High77.Flex81.basic_iff
#print axioms High77.Flex81.critical_iff
#print axioms High77.Flex81.at_tight
#print axioms High77.Flex81.equivalence
#print axioms High77.Flex81.together
#print axioms High77.Pieces80.interchange
#print axioms Repeat.lemma810
#print axioms Tables79.count
#print axioms Tables79.below
#print axioms Box78.fab78
#print axioms Box78.count78
end RectangularH3.U2Jan.Original

