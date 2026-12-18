import ElevenLiftSlots

namespace RectangularH3.ElevenCore

def reserveAllocation (T : ℕ) (h : 47 ≤ 3*T) :
    Fin 47 ↪ Fin 3 × Fin T where
  toFun j := (⟨j.val % 3, by omega⟩, ⟨j.val / 3, by have := j.isLt; omega⟩)
  inj' := by
    intro i j he
    have h1 := congrArg (fun p : Fin 3 × Fin T => p.1.val) he
    have h2 := congrArg (fun p : Fin 3 × Fin T => p.2.val) he
    change i.val % 3 = j.val % 3 at h1
    change i.val / 3 = j.val / 3 at h2
    apply Fin.ext
    omega

def reserveSlots (B T : ℕ) (hT : 47 ≤ 3*T) (hB : 4*T ≤ B) :
    Fin 47 × Fin 4 ↪ Fin 3 × Fin B where
  toFun p := ((reserveAllocation T hT p.1).1,
    fourSlots B T hB ((reserveAllocation T hT p.1).2,p.2))
  inj' := by
    intro p q he
    have h1 := congrArg Prod.fst he
    have h2 := (fourSlots B T hB).injective (congrArg Prod.snd he)
    have h3 := (reserveAllocation T hT).injective
      (Prod.ext h1 (congrArg Prod.fst h2))
    exact Prod.ext h3 (congrArg Prod.snd h2)

def elevenReserveSlots (b : ℕ) (hb : 70 ≤ b) :
    Fin 47 × Fin 4 ↪ Fin 3 × Fin (b-6) :=
  reserveSlots (b-6) ((b-6)/4)
    (fourSlots_capacity b hb).2.2 (fourSlots_capacity b hb).1

end RectangularH3.ElevenCore
