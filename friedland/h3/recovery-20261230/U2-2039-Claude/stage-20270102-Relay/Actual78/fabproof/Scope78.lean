import SharedOriginal
import U2Choices78
import Tables78
import Thin78
import Union78
namespace RectangularH3.U2Jan.Original
open Backwards107 Backwards107.YearEnd Reduction980 HalfBox Boundary
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 14500000

def scope78 (D:Scope) : Scope := fun a b c =>
  let t:=c-(a+b-2)
  sectionOf D a b c ∧ (a,b,c)∉Tables78.paid ∧
    (Core a b t → ¬Edge a b t → High77.LocalChoices78 a b t)

theorem port78 (D:Scope) : secondPort1113 (sectionOf D) ↔ secondPort1113 (scope78 D) := by
  constructor
  · intro g a b c st p
    exact g st ⟨p.1.1,p.2⟩
  intro g a b c st p cap edge f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 hard
  by_cases hit:(a,b,c)∈Tables78.paid
  · exact (Tables78.covered hit).2
  refine g st ⟨⟨p.1,hit,?_⟩,p.2⟩ cap edge f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 hard
  intro co ne
  have frac:=(p.1.2.1.2.1.2.2 co ne).1.2.1
  exact High77.localChoices78 co ne (by omega)

theorem u2_exact78 : Claim ↔
    secondPort1113 (scope78 bounded) ∧ secondPort1113 (scope78 unbounded) :=
  final_split.trans (and_congr (port78 bounded) (port78 unbounded))

theorem scope_exact78 : (Claim ∧ finite1275) ↔
    ((secondPort1113 (scope78 bounded) ∧ secondPort1113 (scope78 unbounded)) ∧
      Box193 (Box78.thin A) ∧ Box193 (Box78.thin B)) :=
  and_congr u2_exact78 Box78.fab78

open Box78 in
theorem certified_away (D:Scope) {a b r:ℕ} (h:(a,b,r)∈Box78.cases78) :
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

#print axioms certified_away
#print axioms Box78.count78
#print axioms Box78.grids78
#print axioms u2_exact78
#print axioms scope_exact78
#print axioms High77.Glue78.Relax.simultaneous78
#print axioms High77.Glue78.Relax.glue
#print axioms High77.Glue78.simultaneous78
#print axioms High77.Global78.restore_full
#print axioms High77.localChoices78
#print axioms Repeat.lemma810
#print axioms Box78.result78
#print axioms Box78.FA78
#print axioms Box78.FB78
#print axioms Tables78.count
#print axioms Tables78.exact_count
#print axioms Tables78.below
#print axioms Tables78.finite_iff
end RectangularH3.U2Jan.Original

