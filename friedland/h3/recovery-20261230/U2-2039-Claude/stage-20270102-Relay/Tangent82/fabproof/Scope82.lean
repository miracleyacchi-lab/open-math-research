import Scope81
import U2Bridge82
namespace RectangularH3.U2Jan.Original
open Backwards107 Backwards107.YearEnd Reduction980 HalfBox Boundary High77.Tangent82
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 14500000

def localFailure (a b c:ℕ) :=
  let t:=c-(a+b-2)
  Core a b t → ¬Edge a b t → Obstruction a b c t (expected a b c)

def scope82 (D:Scope) : Scope := fun a b c =>
  scope81 D a b c ∧ localFailure a b c

theorem failure_of_bad {D:Scope} {a b c:ℕ} (h:scope81 D a b c)
    (le:a+b-2≤c) (bad:¬GridSpan a b c (expected a b c)) : localFailure a b c := by
  intro co ne
  have frac:=(h.1.2.1.2.1.2.2 co ne).1.2.1
  have f:=alternative co ne (by omega)
  dsimp only at f
  rw [Nat.add_sub_of_le le] at f
  exact f.resolve_left bad

theorem port82 (D:Scope) : secondPort1113 (scope81 D) ↔ secondPort1113 (scope82 D) := by
  constructor
  · intro g a b c st p
    exact g st ⟨p.1.1,p.2⟩
  intro g a b c st p cap edge f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 hard
  by_contra bad
  have r:=failure_of_bad p.1 (by unfold L at edge;omega) bad
  exact bad (g st ⟨⟨p.1,r⟩,p.2⟩ cap edge f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 hard)

theorem u2_exact82 : Claim ↔
    secondPort1113 (scope82 bounded) ∧ secondPort1113 (scope82 unbounded) :=
  u2_exact81.trans (and_congr (port82 bounded) (port82 unbounded))

theorem scope_exact82 : (Claim ∧ finite1275) ↔
    ((secondPort1113 (scope82 bounded) ∧ secondPort1113 (scope82 unbounded)) ∧
      Box193 (Box78.thin A) ∧ Box193 (Box78.thin B)) :=
  and_congr u2_exact82 Box78.fab78

#print axioms actual_grid
#print axioms realized_grid
#print axioms alternative
#print axioms scope_exact82
#print axioms Repeat.lemma810
end RectangularH3.U2Jan.Original

