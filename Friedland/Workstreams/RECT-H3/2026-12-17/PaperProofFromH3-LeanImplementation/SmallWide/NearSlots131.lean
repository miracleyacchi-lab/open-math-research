import NearLoad131
import Mathlib.Logic.Function.Basic

/-! Witness actual distinct third slots for the nonpadding labels of
every packet. The trace accounts for the exact recorded placement; the
capacity result does not replace placements with scalar budgets. -/
namespace RectangularH3.SmallWide.Near131

noncomputable def padPacket {m e : ℕ} (positions : Fin m ↪ Fin e) (w : Fin m → ℕ) :
    Fin e → ℕ := Function.extend positions w (fun _ => 0)

noncomputable def assignPacket {m e : ℕ} (positions : Fin m ↪ Fin e)
    (load : Fin e → ℕ) (w : Fin m → ℕ) : Fin m ↪ Fin e :=
  positions.trans (align load (padPacket positions w)).symm.toEmbedding

theorem addPacket_actual {m e : ℕ} (positions : Fin m ↪ Fin e)
    (load : Fin e → ℕ) (w : Fin m → ℕ) (i : Fin m) :
    addPacket load (padPacket positions w) (assignPacket positions load w i) =
      load (assignPacket positions load w i) + w i := by
  unfold addPacket
  congr 1
  have h : align load (padPacket positions w) (assignPacket positions load w i) =
      positions i := (align load (padPacket positions w)).apply_symm_apply _
  rw [h]
  exact positions.injective.extend_apply _ _ _

noncomputable def placementTrace {e : ℕ} (load : Fin e → ℕ)
    (packets : List (Fin e → ℕ)) : List ((Fin e → ℕ) × Equiv.Perm (Fin e)) :=
  match packets with
  | [] => []
  | w::ws => (w,(align load w).symm)::placementTrace (addPacket load w) ws

theorem placementTrace_weights {e : ℕ} (load : Fin e → ℕ) (packets : List (Fin e → ℕ)) :
    (placementTrace load packets).map Prod.fst = packets := by
  induction packets generalizing load with
  | nil => rfl
  | cons w ws ih => simp [placementTrace, ih]

theorem placementTrace_load {e : ℕ} (load : Fin e → ℕ) (packets : List (Fin e → ℕ))
    (i : Fin e) :
    applyPackets load packets i =
      load i + ((placementTrace load packets).map (fun p => p.1 (p.2.symm i))).sum := by
  induction packets generalizing load with
  | nil => simp [applyPackets,placementTrace]
  | cons w ws ih =>
    change applyPackets (addPacket load w) ws i = _
    rw [ih]
    simp [placementTrace,addPacket,Nat.add_assoc]

theorem aggregate_capacity_for_placement {e H K : ℕ} (packets : List (Fin e → ℕ))
    (hw : ∀ p ∈ packets, ∀ i, p i ≤ H)
    (hbudget : (packets.map (fun w => ∑ i, w i)).sum + e*H ≤ e*K) :
    ∃ plan : List ((Fin e → ℕ) × Equiv.Perm (Fin e)),
      plan.map Prod.fst = packets ∧
      ∀ i, (plan.map (fun p => p.1 (p.2.symm i))).sum ≤ K := by
  refine ⟨placementTrace (fun _ => 0) packets, placementTrace_weights _ _,?_⟩
  intro i
  have h := receiver_capacity packets hw hbudget i
  rw [placementTrace_load,zero_add] at h
  exact h

#print axioms addPacket_actual
#print axioms placementTrace_load
#print axioms aggregate_capacity_for_placement
end RectangularH3.SmallWide.Near131
