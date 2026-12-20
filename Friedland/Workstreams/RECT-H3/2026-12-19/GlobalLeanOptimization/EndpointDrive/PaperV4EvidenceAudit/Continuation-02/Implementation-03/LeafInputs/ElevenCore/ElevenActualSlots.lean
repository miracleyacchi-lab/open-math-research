import Mathlib.Data.Fin.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Complex.Basic

namespace RectangularH3.ElevenCore

/-- The fixed 47-product roster has 16,16,15 products on the
three spare rows. Each product has four private coordinates. -/
def elevenLiveReserve (j : Fin 47) : Fin 3 :=
  ⟨j.val / 16,by have := j.isLt; omega⟩

def elevenLiveSlot {B : ℕ} (hB : 64≤B) (j : Fin 47) (i : Fin 4) : Fin B :=
  ⟨4*(j.val % 16)+i.val,by
    have hi := i.isLt
    have hj := Nat.mod_lt j.val (show 0<16 by decide)
    omega⟩

/-- This is the exact no-collision premise of
ElevenActualGraphRecord.eleven_actual_graph_record. -/
theorem eleven_live_slot_inj {B : ℕ} (hB : 64≤B)
    (k l : Fin 47) (i j : Fin 4)
    (hr : elevenLiveReserve k=elevenLiveReserve l)
    (hs : elevenLiveSlot hB k i = elevenLiveSlot hB l j) :
    k=l ∧ i=j := by
  have hd : k.val / 16=l.val / 16 := congrArg Fin.val hr
  have he : 4*(k.val%16)+i.val=4*(l.val%16)+j.val := congrArg Fin.val hs
  have hi := i.isLt
  have hj := j.isLt
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

/-- Original upper-flank width b≥70 and core width B=b−6
suffice for the explicit live roster. -/
theorem eleven_original_hinjection (b : ℕ) (hb : 70≤b) :
    ∃ (r : Fin 47 → Fin 3) (slot : Fin 47 → Fin 4 → Fin (b-6)),
      ∀ k l i j, r k=r l → slot k i=slot l j → k=l ∧ i=j := by
  have hB : 64≤b-6 := by omega
  exact ⟨elevenLiveReserve,elevenLiveSlot hB,eleven_live_slot_inj hB⟩

/-- Original spare-row first vector x=e_j+x₀, encoded without
altering any of the first eight core coordinates. -/
def elevenSpareVector (x₀ : Fin 47 → Fin 8 → ℂ) (k : Fin 47) (t : Fin 11) : ℂ :=
  if h : t.val < 8 then x₀ k ⟨t.val,h⟩ else
    if t.val = 8 + (elevenLiveReserve k).val then 1 else 0

theorem eleven_spare_core (x₀ : Fin 47 → Fin 8 → ℂ) (k : Fin 47) (j : Fin 8) :
    elevenSpareVector x₀ k (Fin.castLE (by decide) j)=x₀ k j := by
  have h : j.val<8 := j.isLt
  simp [elevenSpareVector,h]

/-- Literal values of the two spare-row markings consumed by
`eleven_actual_graph_record`; other rows cannot leak into this packet. -/
theorem eleven_original_same_slots_and_rows (b : ℕ) (hb : 70≤b)
    (x₀ : Fin 47 → Fin 8 → ℂ) :
    ∃ (r : Fin 47 → Fin 3) (slot : Fin 47 → Fin 4 → Fin (b-6))
      (x : Fin 47 → Fin 11 → ℂ),
      (∀ k l i j, r k=r l → slot k i=slot l j → k=l ∧ i=j) ∧
      (∀ k, x k ⟨8+(r k).val,by omega⟩=1) ∧
      (∀ k s, s ≠ r k → x k ⟨8+s.val,by omega⟩=0) ∧
      ∀ k (j : Fin 8), x k (Fin.castLE (by decide) j)=x₀ k j := by
  have hB : 64≤b-6 := by omega
  refine ⟨elevenLiveReserve,elevenLiveSlot hB,elevenSpareVector x₀,
    eleven_live_slot_inj hB,?_,?_,eleven_spare_core x₀⟩
  · intro k
    have h : ¬8+(elevenLiveReserve k).val<8 := by omega
    simp [elevenSpareVector,h]
  · intro k t ht
    have h : ¬8+t.val<8 := by omega
    have ht' : t.val≠(elevenLiveReserve k).val := fun e => ht (Fin.ext e)
    simp [elevenSpareVector,h,ht']

#print axioms eleven_original_hinjection
#print axioms eleven_original_same_slots_and_rows
end RectangularH3.ElevenCore
