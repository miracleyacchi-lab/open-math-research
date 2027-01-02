import U2CutLarge
namespace RectangularH3.U2Jan.LowLayout
open Boundary CentralPlan CentralCycle CentralRounding CentralRate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 34000
variable {a b t : ℕ} (w : Active a b t)
local notation "R0" => rank0 a b t
local notation "T0" => instanceTable a b t
local notation "z0" => shift a b t
local notation "m0" => mass a b t
local notation "D0" => 2*m0-b

/-- The exact convention in §8.45, also for the no-star case. -/
def cutAt (a b t : ℕ) (i : Fin a) :=
  if r (instanceTable a b t) (shift a b t) i.val=0 then ((instanceTable a b t)).d i.val-1 else r (instanceTable a b t) (shift a b t) i.val

include w in
theorem strict (i : Fin a) : 0<cutAt a b t i ∧ cutAt a b t i<(T0).d i.val := by
  have lo := ((inputs w).2.1.2.2 i.val i.isLt).1
  have up := (split w i).2.1
  unfold cutAt
  split <;>omega

def corrected : Relay.Plan a := { layout w with
  v := cutAt a b t
  via := by
    intro i
    have l := (strict w i).2
    have up : (T0).d i.val ≤ (T0).d (Compact.A i).val+1 :=
      spread (by have := w.core.1;omega : 0<a) b R0 _ _
    change cutAt a b t i ≤ (T0).d (Compact.A i).val
    omega }

theorem rangeM (i : Fin a) :
    m0≤(corrected w).M i ∧ (corrected w).M i≤m0+1 := by
  change m0≤(layout w).M i ∧ (layout w).M i≤m0+1
  rw [width]
  exact ⟨((inputs w).1.source i.val i.isLt).1,((inputs w).1.source i.val i.isLt).2.1⟩

theorem projection (g : Fin a) (rev : (corrected w).opposite b g) :
    (corrected w).Anchor g (b-(corrected w).M g) := by
  obtain ⟨lo,hi,hb,ht,_⟩ := w.core
  obtain ⟨lm,cap,_⟩ := smallSide lo hi hb ht w.frac
  have low := (rangeM w g).1
  apply (corrected w).anchor (m:=m0) (d:=D0+2) g rev (strict w) (wide w) _
    (bound w g).1 (fun j => ((inputs w).1.source j.val j.isLt).2.2.2) (fun j => (rangeM w j).1)
  · omega
  · have := (inputs w).2.1.1;omega
  intro p q
  exact (rangeM w p).2.trans (Nat.add_le_add_right (rangeM w q).1 _)

theorem projections (ha : 7≤a) (g : Fin a) :
    (corrected w).Anchor g (b-(corrected w).M g) :=
  projection w g fun j hit rev => (Relay.Plan.no_reverse ha w.core.2.1 g j hit rev).elim

def LocalTests : Prop := ∀i,(corrected w).Local i (b-(corrected w).M i)
    (a+b-2+t-((corrected w).M i+(corrected w).M (prev59 i)))

theorem finish (geom : ∀g,(corrected w).Anchor g (b-(corrected w).M g))
    (test : LocalTests w) : Goal a b t :=
  (corrected w).separated (full_size w) (fun j => (wide w j).le) (bound w) geom test

theorem large (ha : 7≤a) (test : LocalTests w) : Goal a b t :=
  finish w (projections w ha) test

theorem small (rev : ∀g,(corrected w).opposite b g) (test : LocalTests w) : Goal a b t :=
  finish w (fun g => projection w g (rev g)) test

theorem sample : Active 7 20000 6668 :=
  ⟨Submission.examples.2.1.1.1, Submission.examples.2.1.2.1⟩

theorem outer_sample (g : Fin 7) :
    (corrected sample).Anchor g (20000-(corrected sample).M g) :=
  projections sample le_rfl g

#print axioms projection
#print axioms projections
#print axioms large
#print axioms small
#print axioms outer_sample
end
end RectangularH3.U2Jan.LowLayout
