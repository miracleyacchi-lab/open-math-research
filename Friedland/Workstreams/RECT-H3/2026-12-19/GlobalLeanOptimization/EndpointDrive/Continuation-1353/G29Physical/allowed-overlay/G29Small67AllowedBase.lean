import G29Small67Literal
import G29FullWidth33Endpoint

namespace RectangularH3.External.G29.Small67
open RectangularH3.Packet FullPairRoles
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

def sideMask (j : Fin 2208) : Nat :=
  (if actives j 0 then 2^6 else 0) ||| (if actives j 1 then 2^7 else 0)

def classifyAllowed (j : Fin 2208) : Prop :=
  (lLabel j=rLabel j ∧ ((actives j 0=true ∧ actives j 1=false) ∨
                         (actives j 0=false ∧ actives j 1=true))) ∨
  (owner (lLabel j)=owner (rLabel j) ∧ (lLabel j).val<(rLabel j).val ∧
    originalRosterMask (lLabel j)=sideMask j) ∨
  (owner (rLabel j)=owner (lLabel j) ∧ (rLabel j).val<(lLabel j).val ∧
    originalRosterMask (rLabel j)=sideMask j)

instance (j : Fin 2208) : Decidable (classifyAllowed j) := by
  unfold classifyAllowed
  infer_instance

/-- Restriction of the same physical-row predicate to a closed integer block. -/
theorem checked_allowed_of_range (lo count : Nat)
    (h : ∀ t : Fin count, classifyAllowed (Fin.ofNat 2208 (lo+t.val)))
    (j : Fin 2208) (hlo : lo ≤ j.val) (hhi : j.val < lo+count) :
    classifyAllowed j := by
  let t : Fin count := ⟨j.val-lo,by omega⟩
  have e : Fin.ofNat 2208 (lo+t.val) = j := by
    apply Fin.ext
    change (lo+(j.val-lo))%2208=j.val
    rw [Nat.add_sub_of_le hlo,Nat.mod_eq_of_lt j.isLt]
  rw [← e]
  exact h t

end
end RectangularH3.External.G29.Small67
