import EarlyFullConsecutivePackets96
import EarlyReceiverModulo55

namespace RectangularH3.EarlyTransport46

/-- A residual packet really occupies consecutive label positions,
independently of the equivalence used to extract it from a divided margin. -/
theorem residual_batch_coordinate96 {P q : ℕ} (hd : P ∣ q)
    (k : Fin (q/P)) (t : Fin P) :
    (batchNumber hd (k,t)).val = P*k.val+t.val := by
  change t.val + P*k.val = P*k.val+t.val
  exact Nat.add_comm _ _

/-- A physical residual packet is embedded without repetition into
the third-axis receiver slots. Its offset includes the whole paid prefix. -/
theorem residual_actual_packet_modulo96 {P v q Q E : ℕ} (hd : P ∣ q)
    (hQ : v+q=Q) (hE : 0<E) (hfit : P≤E) (k : Fin (q/P)) :
    Function.Injective (fun t : Fin P => receiverSlot hE
      (⟨v + (batchNumber hd (k,t)).val,by
        have h := (batchNumber hd (k,t)).isLt
        omega⟩ : Fin Q)) := by
  have heq : (fun t : Fin P => receiverSlot hE
      (⟨v + (batchNumber hd (k,t)).val,by
        have h := (batchNumber hd (k,t)).isLt
        omega⟩ : Fin Q)) =
      (fun t : Fin P => (⟨(v+P*k.val+t.val)%E,Nat.mod_lt _ hE⟩ : Fin E)) := by
    funext t
    apply Fin.ext
    change (v + (batchNumber hd (k,t)).val)%E = _
    rw [residual_batch_coordinate96, Nat.add_assoc]
  rw [heq]
  exact packetModulo_injective hE hfit (v+P*k.val)

#print axioms residual_batch_coordinate96
#print axioms residual_actual_packet_modulo96
end RectangularH3.EarlyTransport46
