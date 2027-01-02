import U2PhaseCycle
namespace RectangularH3.U2Jan.Shifted
open Boundary CentralPlan CentralCycle CentralRounding CentralRate Compact Relay.Plan
open LowLayout (rank0 shift)
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {a b t δ ρ : ℕ}
local notation "T0" => instanceTable a b t
local notation "R0" => rank0 a b t

theorem span_pair (w : LowLayout.Active a b t) (dv : a∣ρ*R0) (i j : Fin a)
    (same : (next59 i).val%ρ=j.val%ρ) :
    b+(T0).d i.val=count59 R0 i+count59 R0 j := by
  have q : count59 R0 (next59 i)=count59 R0 j :=
    (period (by have := w.core.1;omega) dv same).1
  have r := LowLayout.wide w i
  rw [LowLayout.width,LowLayout.width,q] at r
  exact r

theorem casesFive : ∀i j : Fin 5, arc i j → arc j i →
    (j=A i ∧ i≠A j) ∨ (i=A j ∧ j≠A i) := by decide +kernel

theorem casesSix : ∀i j : Fin 6, arc i j → arc j i →
    (next59 i).val%2=j.val%2 ∧ (next59 j).val%2=i.val%2 ∧
    j≠A i ∧ i≠A j ∧ (i.val%2=0 ∨ j.val%2=0) := by decide +kernel

theorem five (w : LowLayout.Active 5 b t) (dv : 5∣expected 5 b (5+b-2+t)) : Goal 5 b t := by
  rw [←LowLayout.expect w.core.1] at dv
  have per : 5∣1*rank0 5 b t := by simpa using dv
  obtain ⟨δ,v,cut⟩ := chooseShift w per
  apply pair_grid v
  intro i j ij ji
  have x := span_pair w per i j (by omega)
  have y := span_pair w per j i (by omega)
  have L := (strict v i).1
  have R := (strict v j).1
  unfold number
  rw [cut i (by omega),cut j (by omega)]
  rcases casesFive _ _ ij ji with ⟨l,r⟩|⟨l,r⟩
  · rw [if_pos l,if_neg r];omega
  rw [if_neg r,if_pos l];omega

theorem six (w : LowLayout.Active 6 b t) (dv : 3∣expected 6 b (6+b-2+t)) : Goal 6 b t := by
  rw [←LowLayout.expect w.core.1] at dv
  have per : 6∣2*rank0 6 b t := by omega
  obtain ⟨δ,v,cut⟩ := chooseShift w per
  apply pair_grid v
  intro i j ij ji
  obtain ⟨a1,a2,ni,nj,alt⟩ := casesSix i j ij ji
  have x := span_pair w per i j a1
  have y := span_pair w per j i a2
  have L := (strict v i).1
  have R := (strict v j).1
  unfold number
  rw [if_neg ni,if_neg nj]
  rcases alt with l|r
  · rw [cut i l];omega
  rw [cut j r];omega

theorem change_works :
    ¬LowLayout.PairOK 6 2001 674 ∧ GridSpan 6 2001 2679 (expected 6 2001 2679) :=
  ⟨by decide +kernel, six (b:=2001) (t:=674)
     ⟨by unfold Core;decide +kernel,by decide⟩ (by rw [←LowLayout.expect (by decide)];decide +kernel)⟩

#print axioms five
#print axioms six
#print axioms change_works
end
end RectangularH3.U2Jan.Shifted
