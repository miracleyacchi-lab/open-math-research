import ElevenReserveAllocation
import ElevenJointLiftingDense

namespace RectangularH3.ElevenCore

abbrev RowSlots (T : ℕ) (h : 47 ≤ 3*T) (r : Fin 3) :=
  {p : Fin 47 × Fin 4 // (reserveAllocation T h p.1).1 = r}

def slotColumn (B T : ℕ) (hB : 4*T ≤ B) (hT : 47 ≤ 3*T)
    (p : Fin 47 × Fin 4) : Fin B :=
  (reserveSlots B T hT hB p).2

theorem slotColumn_row_injective (B T : ℕ) (hB : 4*T ≤ B)
    (hT : 47 ≤ 3*T) (r : Fin 3) :
    Function.Injective (fun p : RowSlots T hT r => slotColumn B T hB hT p.val) := by
  intro p q he
  apply Subtype.ext
  apply (reserveSlots B T hT hB).injective
  apply Prod.ext
  · exact p.property.trans q.property.symm
  · exact he

noncomputable def slotWitness (B T : ℕ) (hB : 4*T ≤ B)
    (hT : 47 ≤ 3*T) (j : Fin 47) (i : Fin 4) : Fin B → ℂ :=
  Pi.single (slotColumn B T hB hT (j,i)) 1

noncomputable def slotMinor (B T : ℕ) (hB : 4*T ≤ B)
    (hT : 47 ≤ 3*T) (r : Fin 3)
    (v : Fin 47 → Fin 4 → Fin B → ℂ) :
    Matrix (RowSlots T hT r) (RowSlots T hT r) ℂ :=
  fun p q => v q.val.1 q.val.2 (slotColumn B T hB hT p.val)

theorem slotMinor_witness (B T : ℕ) (hB : 4*T ≤ B)
    (hT : 47 ≤ 3*T) (r : Fin 3) :
    slotMinor B T hB hT r (slotWitness B T hB hT) = 1 := by
  classical
  ext p q
  have hi := slotColumn_row_injective B T hB hT r
  by_cases h : p = q
  · subst q
    simp [slotMinor,slotWitness,Matrix.one_apply]
  · have hc : slotColumn B T hB hT p.val ≠ slotColumn B T hB hT q.val :=
      fun he => h (hi he)
    simp [slotMinor,slotWitness,Pi.single_apply,Matrix.one_apply,h,hc,Ne.symm hc]

theorem slotMinor_witness_nonzero (B T : ℕ) (hB : 4*T ≤ B)
    (hT : 47 ≤ 3*T) (r : Fin 3) :
    (slotMinor B T hB hT r (slotWitness B T hB hT)).det ≠ 0 := by
  rw [slotMinor_witness]
  simp

end RectangularH3.ElevenCore
