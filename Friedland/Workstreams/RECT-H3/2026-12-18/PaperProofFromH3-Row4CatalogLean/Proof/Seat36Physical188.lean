import Seat36Geometry188
import TwoTicketPhysicalOrigin188
import LiteralQuotient154

namespace RectangularH3.SmallWide.Split188.Seat36
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split186 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.RepChart153
noncomputable section

theorem physical16 (y : ListOf 722 71) (z : ListOf 722 128)
    (hp : (pivotLeft (labels y ticket16.succ) ticket16.es).det ≠ 0)
    (u : Fin 3) :
    box (axis (1 : Fin 17)) (ticket16.eval (Matrix.of y) u) (z (lab roster 16 v16)) ∈
      sameRaw roster next addr y z := by
  let U : Matrix (Fin 42) (Fin 71) ℂ := labels y ticket16.succ
  let E : Fin 42 ⊕ Fin (71-42) ≃ Fin 71 := ticket16.es.symm
  have he : (pivotBlock E U).det ≠ 0 := hp
  have hQ₀ : QuotientSplit U (literalHeadQuotient E U) :=
    literalHeadQuotient_split E U he
  have hframe : rawKernelFrame U E.symm = literalHeadQuotient E U := by
    unfold rawKernelFrame literalHeadQuotient
    rfl
  rw [← hframe] at hQ₀
  have hQ : QuotientSplit (labels y ticket16.succ)
      (rawKernelFrame (labels y ticket16.succ) ticket16.es) := hQ₀
  obtain ⟨ho,hf,hu⟩ := cyclic_pair_alignment roster next 16 v16
  rw [← ink16]
  exact ticket16.literal_core_row roster next addr y z 16 v16 _
    (fun l => (congrArg (rawX roster) (owner16 l)).trans (ho l))
    (fun l => (congrArg (rawFull roster next) (owner16 l)).trans (hf l))
    (fun l => (congrArg (rawX roster) (succ16 l)).trans (hu l))
    rfl hQ tail16 cover16 coreEquiv16 (fun _ => rfl) u

#print axioms physical16

theorem physical15 (y : ListOf 722 71) (z : ListOf 722 128)
    (hp : (pivotLeft (labels y ticket15.succ) ticket15.es).det ≠ 0)
    (u : Fin 1) :
    box (axis (1 : Fin 17)) (ticket15.eval (Matrix.of y) u) (z (lab roster 15 v15)) ∈
      sameRaw roster next addr y z := by
  let U : Matrix (Fin 43) (Fin 71) ℂ := labels y ticket15.succ
  let E : Fin 43 ⊕ Fin (71-43) ≃ Fin 71 := ticket15.es.symm
  have he : (pivotBlock E U).det ≠ 0 := hp
  have hQ₀ : QuotientSplit U (literalHeadQuotient E U) :=
    literalHeadQuotient_split E U he
  have hframe : rawKernelFrame U E.symm = literalHeadQuotient E U := by
    unfold rawKernelFrame literalHeadQuotient
    rfl
  rw [← hframe] at hQ₀
  have hQ : QuotientSplit (labels y ticket15.succ)
      (rawKernelFrame (labels y ticket15.succ) ticket15.es) := hQ₀
  obtain ⟨ho,hf,hu⟩ := cyclic_pair_alignment roster next 15 v15
  rw [← ink15]
  exact ticket15.literal_core_row roster next addr y z 15 v15 _
    (fun l => (congrArg (rawX roster) (owner15 l)).trans (ho l))
    (fun l => (congrArg (rawFull roster next) (owner15 l)).trans (hf l))
    (fun l => (congrArg (rawX roster) (succ15 l)).trans (hu l))
    rfl hQ tail15 cover15 coreEquiv15 (fun _ => rfl) u

#print axioms physical15

end
end RectangularH3.SmallWide.Split188.Seat36
