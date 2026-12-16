import WideRoster29
import WideQ2S29A0
import WideQ3S29A0
import WideQ3S29A1
import WideQ3S29A2

namespace RectangularH3.Wide29
set_option maxHeartbeats 7500000
set_option maxRecDepth 64000

theorem cards : (desired 2).length = 72 ∧ (desired 3).length = 150 := by
  decide +kernel

theorem rows2 : Records (desired 2) := by
  have h : desired 2 = WideQ2S29A0Keys.reverse := by decide +kernel
  have r : Records (desired 2).reverse := by rw [h,List.reverse_reverse]; exact WideQ2S29A0Proof
  have reverseR {l : List Rate} (H : Records l) : Records l.reverse := by
    induction H with
    | nil => exact .nil
    | cons a q p v l r _ ih =>
      rw [List.reverse_cons]
      exact ih.append (.cons a q p v [] r .nil)
  simpa using reverseR r

theorem rows3 : Records (desired 3) := by
  let L := WideQ3S29A2Keys ++ (WideQ3S29A1Keys ++ WideQ3S29A0Keys)
  have h : desired 3 = L.reverse := by decide +kernel
  have r : Records L :=
    WideQ3S29A2Proof.append (WideQ3S29A1Proof.append WideQ3S29A0Proof)
  have reverseR {l : List Rate} (H : Records l) : Records l.reverse := by
    induction H with
    | nil => exact .nil
    | cons a q p v l r _ ih =>
      rw [List.reverse_cons]
      exact ih.append (.cons a q p v [] r .nil)
  rw [h]
  exact reverseR r

#print axioms cards
#print axioms rows2
#print axioms rows3
end RectangularH3.Wide29
