import SharedOriginal
import U2Final80
import Frontier79
import Thin78
import Union78
namespace RectangularH3.U2Jan.Original
open Backwards107 Backwards107.YearEnd Reduction980 HalfBox Boundary
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 14500000

def scope80 (D:Scope) : Scope := fun a b c =>
  let t:=c-(a+b-2)
  sectionOf D a b c ∧ (a,b,c)∉Tables79.paid ∧
    (Core a b t → ¬Edge a b t → High77.AtAll80 a b t)

theorem port80 (D:Scope) : secondPort1113 (sectionOf D) ↔ secondPort1113 (scope80 D) := by
  constructor
  · intro g a b c st p
    exact g st ⟨p.1.1,p.2⟩
  intro g a b c st p cap edge f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 hard
  by_cases hit:(a,b,c)∈Tables79.paid
  · exact (Tables79.covered hit).2
  refine g st ⟨⟨p.1,hit,?_⟩,p.2⟩ cap edge f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 hard
  intro co ne
  have frac:=(p.1.2.1.2.1.2.2 co ne).1.2.1
  exact High77.atAll80 co ne (by omega)

theorem u2_exact80 : Claim ↔
    secondPort1113 (scope80 bounded) ∧ secondPort1113 (scope80 unbounded) :=
  final_split.trans (and_congr (port80 bounded) (port80 unbounded))

theorem scope_exact80 : (Claim ∧ finite1275) ↔
    ((secondPort1113 (scope80 bounded) ∧ secondPort1113 (scope80 unbounded)) ∧
      Box193 (Box78.thin A) ∧ Box193 (Box78.thin B)) :=
  and_congr u2_exact80 Box78.fab78

open Box78 in
theorem certified_away80 (D:Scope) {a b r:ℕ} (h:(a,b,r)∈Box78.cases78) :
    ¬Box78.thin D a b r := by
  intro bad
  have ok:=Box78.grids78 a b r h
  have hit:PlusBoxes.hits a b r=true := by
    rcases Finset.mem_union.mp h with j|j
    · exact List.all_eq_true.mp Literal4125.cert_allCases.eligibleRows _ (List.mem_toFinset.mp j)
    obtain ⟨w,m,eq⟩:=Finset.mem_image.mp j
    simp only [unpack78,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩:=eq
    have v:=(ok_set78.facts w (List.mem_toFinset.mp m)).2.2
    exact (Bool.and_eq_true_iff.mp v).2
  exact Bool.noConfusion (((pair_exact ok.1 ok.2.1).mpr hit).symm.trans bad.2)

#print axioms certified_away80
#print axioms Box78.count78
#print axioms Box78.grids78
#print axioms u2_exact80
#print axioms scope_exact80
#print axioms High77.Glue78.Relax.simultaneous78
#print axioms High77.Glue78.Relax.glue
#print axioms High77.Glue78.simultaneous78
#print axioms High77.Global78.restore_full
#print axioms High77.atAll80
#print axioms High77.Pieces80.interchange
#print axioms High77.Pieces80.exact_reduction
#print axioms High77.Pieces80.conclude
#print axioms High77.Receiver79.prescribe
#print axioms High77.Receiver79.widths
#print axioms High77.Receiver79.by_rank
#print axioms High77.Receiver79.hall_iff
#print axioms High77.Receiver79.lifting
#print axioms Repeat.lemma810
#print axioms Box78.result78
#print axioms Box78.FA78
#print axioms Box78.FB78
#print axioms Tables79.count
#print axioms Tables79.exact_count
#print axioms Tables79.below
#print axioms Tables79.finite_iff
end RectangularH3.U2Jan.Original



