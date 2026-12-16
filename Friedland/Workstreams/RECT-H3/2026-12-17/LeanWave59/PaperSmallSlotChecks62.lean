import PaperSmallSlotData62
import EchoForestRead39

open scoped BigOperators
namespace RectangularH3.Paper.SmallSeam
open RectangularH3.Wide29.Forest39.Raster
def tEntry := Bundle.table radix tRow
def vEntry (j : Nat) := Bundle.table radix (vRow j)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

private theorem baseCap : Bundle.cap 36 radix 1008 1008 tRow baseEntry := by
  decide +kernel
private theorem baseProducts : run 36 (fun i =>
    Bundle.product 1009 36 radix tRow baseEntry i=true)=true := by
  decide +kernel
theorem base_mod_check :
    rhs (p:=1009) (n:=36) baseEntry*(lhs tEntry).map (Int.castRingHom (ZMod 1009))=1 :=
  read_inverse (Bundle.checked baseCap (by
    apply Bundle.all_true
    intro i hi
    exact read baseProducts ⟨i,hi⟩))

abbrev quoCheck (j : Nat) : Prop :=
  Bundle.cap 10 radix 1008 1008 (vRow j) (qEntry j) ∧
    run 10 (fun i => Bundle.product 1009 10 radix (vRow j) (qEntry j) i=true)=true

private theorem quotientTableCheck : run 26 quoCheck=true := by
  decide +kernel

theorem quotient_mod_check (z : Fin 26) :
    rhs (p:=1009) (n:=10) (qEntry z.val)*(lhs (vEntry z.val)).map (Int.castRingHom (ZMod 1009))=1 := by
  have h := read quotientTableCheck z
  apply read_inverse
  apply Bundle.checked h.1
  apply Bundle.all_true
  intro i hi
  exact read h.2 ⟨i,hi⟩

private theorem xyBound : run 26 (fun j => run 6 (fun k =>
    x j k≤1008 ∧ y j k≤1008)=true)=true := by decide +kernel
private theorem directionBound (j : Fin 26) (i k : Nat) (hk : k < 36) :
    directionEntry j.val i k ≤ 1008 := by
  have h := read (read xyBound j) ⟨k%6,Nat.mod_lt k (by decide)⟩
  unfold directionEntry
  split <;> split
  · exact h.2
  · decide
  · exact (read (read xyBound j) ⟨k/6, by omega⟩).1
  · decide

def packedProjection (z i k : Nat) :=
  Bundle.digit radix (Bundle.total tRow (directionEntry z i) 36) (26+k) % 1009

private theorem projectionTableCheck : run 26 (fun z => run 10 (fun i => run 10 (fun k =>
    packedProjection z i k=qEntry z i k)=true)=true)=true := by decide +kernel

theorem projected_mod_check (z : Fin 26) (i k : Fin 10) :
    (∑ w : Fin 36, (directionEntry z.val i.val w.val : ZMod 1009) *
      (tEntry w.val (26+k.val) : ZMod 1009)) = (qEntry z.val i.val k.val : ZMod 1009) := by
  have hc := read (read (read projectionTableCheck z) i) k
  unfold packedProjection at hc
  have hx := Bundle.extract (A:=tRow) (V:=directionEntry z.val i.val) baseCap.1
    (fun w hw t ht => read (read baseCap.2.1 ⟨w,hw⟩) ⟨t,ht⟩)
    (fun w hw => directionBound z i.val w hw) (26+k.val) (by omega)
  rw [hx] at hc
  change (tally (fun w => directionEntry z.val i.val w *
      tEntry w (26+k.val)) 36) % 1009 = qEntry z.val i.val k.val at hc
  have hz := congrArg (fun a : Nat => (a : ZMod 1009)) hc
  rw [ZMod.natCast_mod,tally_eq,Nat.cast_sum] at hz
  simpa only [Nat.cast_mul] using hz

theorem coefficient_check : run 20 (fun i =>
    let j := 6+i
    x j 0≠0 ∧ y j 0≠0 ∧ (x j 0+x j 1)%1009≠0 ∧
      (run 4 (fun k => x j (2+k)≠0)=true) ∧
      (tally (fun k => x j (1+k)) 5)%1009≠0)=true := by decide +kernel

#print axioms base_mod_check
#print axioms quotient_mod_check
#print axioms projected_mod_check
#print axioms coefficient_check
end RectangularH3.Paper.SmallSeam
