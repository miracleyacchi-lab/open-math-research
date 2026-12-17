import ThirdCanonicalActualPacketWidth103
import ThirdPhysicalTable105
import Mathlib.Tactic.FinCases

namespace RectangularH3.FiveThird105

open EarlyTransport46
open scoped BigOperators

def cls23 (i : Fin 5) : Fin 2 := if i.val < 3 then 0 else 1
def w23 (j : Fin 2) : Nat := j.val+1
def M23 (i : Fin 5) : Nat := if i.val=4 then 13 else 12
def Q23 (j : Fin 2) (g : Fin 5) : Nat :=
  if j=0 then [8, 0, 0, 24, 4].getD g.val 0 else [0, 10, 15, 0, 0].getD g.val 0

abbrev ok23 (i g : Fin 5) : Prop := i ≠ g ∧ finRotate 5 i ≠ g

abbrev P230 := Fin 13
def s230 (p : P230) : {i : Fin 5 // cls23 i = 0} :=
  ⟨Fin.ofNat 5 ([0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2].getD p.val 0), by fin_cases p <;> decide⟩
def t230 (p : P230) : Fin 5 := Fin.ofNat 5 ([3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 4, 4].getD p.val 0)
def z230 (p : P230) : Nat := [3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 2, 2].getD p.val 0
def ss230 (p : P230) : Nat := [0, 3, 6, 9, 0, 3, 6, 9, 0, 2, 5, 8, 10].getD p.val 0
def ts230 (p : P230) : Nat := [0, 3, 6, 9, 12, 15, 18, 21, 0, 2, 5, 0, 2].getD p.val 0

set_option maxHeartbeats 6000000 in
noncomputable def plan230 :
    PhysicalPacketPlan96 (fun i : {i : Fin 5 // cls23 i = 0} => M23 i.val)
      (Q23 0) (w23 0+1) (fun i g => ok23 i.val g) :=
  physicalPlanOfTable105 (fun i : {i : Fin 5 // cls23 i = 0} => M23 i.val)
    (Q23 0) (w23 0+1) (fun i g => ok23 i.val g)
    z230 ss230 ts230 s230 t230
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

abbrev P231 := Fin 6
def s231 (p : P231) : {i : Fin 5 // cls23 i = 1} :=
  ⟨Fin.ofNat 5 ([3, 3, 3, 4, 4, 4].getD p.val 0), by fin_cases p <;> decide⟩
def t231 (p : P231) : Fin 5 := Fin.ofNat 5 ([2, 2, 2, 1, 1, 2].getD p.val 0)
def z231 (p : P231) : Nat := [4, 4, 4, 5, 5, 3].getD p.val 0
def ss231 (p : P231) : Nat := [0, 4, 8, 0, 5, 10].getD p.val 0
def ts231 (p : P231) : Nat := [0, 4, 8, 0, 5, 12].getD p.val 0

set_option maxHeartbeats 6000000 in
noncomputable def plan231 :
    PhysicalPacketPlan96 (fun i : {i : Fin 5 // cls23 i = 1} => M23 i.val)
      (Q23 1) (w23 1+1) (fun i g => ok23 i.val g) :=
  physicalPlanOfTable105 (fun i : {i : Fin 5 // cls23 i = 1} => M23 i.val)
    (Q23 1) (w23 1+1) (fun i g => ok23 i.val g)
    z231 ss231 ts231 s231 t231
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

noncomputable def plan23 :
    PurePlans98 cls23 M23 Q23 w23 ok23 :=
  Fin.cases plan230 (Fin.cases plan231 Fin.elim0)

private theorem hp023 : ∀ p : P230, z230 p ≤ 29-(M23 (t230 p)+M23 ((finRotate 5).symm (t230 p))) := by decide +kernel
private theorem hp123 : ∀ p : P231, z231 p ≤ 29-(M23 (t231 p)+M23 ((finRotate 5).symm (t231 p))) := by decide +kernel

noncomputable def roster23 : (Σ g : Fin 5, Fin (M23 g)) ≃ Fin 61 :=
  (Fintype.equivFin _).trans <| finCongr <| by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    decide +kernel

set_option maxHeartbeats 6000000 in
theorem five_third_grid23W105 : GridSpan 5 23 29 61 := by
  refine grid_of_actual_width_canonical_plan103 (by decide) M23 (roster23)
    cls23 Q23 w23 plan23 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro g j p hg
  subst g
  fin_cases j
  · exact hp023 p
  · exact hp123 p

#print axioms five_third_grid23W105
end RectangularH3.FiveThird105
