import Seat37Coordinates194
import Seat36Geometry188

namespace RectangularH3.SmallWide.Split188.Seat37
open RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split158
noncomputable section
abbrev mass := Seat36.mass
abbrev start := Seat36.start
abbrev roster := Seat36.roster
abbrev addr := Seat36.addr
abbrev next := Seat36.next
abbrev ink := Seat36.ink
abbrev coreWidth := Seat36.coreWidth
abbrev tailWidth := Seat36.tailWidth

theorem owner16 (l : Fin ticket16.n) : ticket16.owner l = lab roster 16 l := by
  apply Fin.ext
  change 679 + l.val = start 16 + l.val
  rfl

theorem owner15 (l : Fin ticket15.n) : ticket15.owner l = lab roster 15 l := by
  apply Fin.ext
  change 637 + l.val = start 15 + l.val
  rfl

theorem succ16 (l : Fin ticket16.s) : ticket16.succ l = lab roster (next 16) l := by
  apply Fin.ext
  change l.val = start (next 16) + l.val
  rw [show next 16 = 0 by decide +kernel, show start 0 = 0 by decide, Nat.zero_add]

theorem succ15 (l : Fin ticket15.s) : ticket15.succ l = lab roster (next 15) l := by
  apply Fin.ext
  change 679+l.val = start (next 15) + l.val
  rw [show next 15 = 16 by decide +kernel]
  rfl

def v16 : Fin (mass 16) := ⟨42, by decide⟩
def v15 : Fin (mass 15) := ⟨40, by decide⟩

private theorem localMark (g : Fin 17) (j : Fin (mass g)) :
    roster.symm (lab roster g j) = ⟨g,j⟩ := roster.symm_apply_apply _

theorem ink16 : addr.ink (lab roster 16 v16) = axis (1 : Fin 17) := by
  have he := congrArg (fun p : Σ g, Fin (mass g) => ink p.1 p.2) (localMark 16 v16)
  have hn : ink 16 v16 = 1 := by decide +kernel
  exact congrArg axis (he.trans hn)

theorem ink15 : addr.ink (lab roster 15 v15) = axis (1 : Fin 17) := by
  have he := congrArg (fun p : Σ g, Fin (mass g) => ink p.1 p.2) (localMark 15 v15)
  have hn : ink 15 v15 = 1 := by decide +kernel
  exact congrArg axis (he.trans hn)


private theorem packet16 (l : Fin (mass 16)) : addr.packet (lab roster 16 l) = 32 := by
  let f : (Σ g, Fin (mass g)) → ℕ :=
    fun p => 2*p.1.val + if p.2.val < coreWidth p.1 + tailWidth p.1 then 0 else 1
  calc
    _ = f ⟨16,l⟩ := congrArg f (localMark 16 l)
    _ = 32 := by
      change 2 * (↑(16 : Fin 17) : ℕ) +
        (if l.val < coreWidth 16 + tailWidth 16 then 0 else 1) = 32
      have hh : l.val < 29+14 := l.isLt
      simp only [show coreWidth 16 = 29 by decide, show tailWidth 16 = 14 by decide, if_pos hh]; rfl

private theorem tailLabel16 (l : Fin (mass 16)) :
    addr.tail (lab roster 16 l) = if 29 ≤ l.val then some (l.val-29+1) else none := by
  let f : (Σ g, Fin (mass g)) → Option ℕ :=
    fun p => if coreWidth p.1 ≤ p.2.val ∧ p.2.val < coreWidth p.1 + tailWidth p.1
      then some (p.2.val-coreWidth p.1+1) else none
  calc
    _ = f ⟨16,l⟩ := congrArg f (localMark 16 l)
    _ = _ := by
      change (if coreWidth 16 ≤ l.val ∧ l.val < coreWidth 16+tailWidth 16
        then some (l.val-coreWidth 16+1) else none) = _
      have hh : l.val < 29+14 := l.isLt
      simp only [show coreWidth 16 = 29 by decide, show tailWidth 16 = 14 by decide, hh, and_true]

theorem tail16 : addr.tail (lab roster 16 v16) = some 14 := by
  rw [tailLabel16]
  decide +kernel

private theorem labelEq16 (l : Fin (mass 16)) :
    lab roster 16 l = lab roster 16 v16 ↔ l = v16 := by
  constructor
  · intro hh
    apply Fin.ext
    have hv := congrArg Fin.val hh
    change start 16+l.val = start 16+v16.val at hv
    omega
  · rintro rfl
    rfl

theorem cover16 (l : Fin ticket16.n) (n : ℕ) (V : Coords 17)
    (hl : addr.atTail (lab roster 16 v16) (ticket16.owner l) = .tail n V) (hn : n < 14) :
    ∃ p, ticket16.earlier p = l := by
  change Fin 43 at l
  rw [owner16 l, SplitAddress.atTail, packet16 l, packet16 v16] at hl
  simp only [labelEq16 l, ne_self_iff_false, or_false] at hl
  by_cases hlv : l = v16
  · rw [if_pos hlv] at hl
    contradiction
  · rw [if_neg hlv, tailLabel16] at hl
    by_cases hlo : 29 ≤ l.val
    · rw [if_pos hlo] at hl
      have he : l.val - 29 + 1 = n := (TailRole.tail.inj hl).1
      refine ⟨⟨l.val - 29, by change l.val - 29 < 13; omega⟩, Fin.ext ?_⟩
      change 29+(l.val-29) = l.val
      omega
    · rw [if_neg hlo] at hl
      contradiction

theorem coreTest16 (l : Fin ticket16.n) :
    isCore (addr.atTail (lab roster 16 v16) (ticket16.owner l)) = true ↔ l.val < 29 := by
  change Fin 43 at l
  rw [owner16 l, SplitAddress.atTail, packet16 l, packet16 v16]
  simp only [labelEq16 l, ne_self_iff_false, or_false]
  by_cases hlv : l = v16
  · rw [if_pos hlv, hlv]; decide +kernel
  · rw [if_neg hlv, tailLabel16]
    by_cases hlo : 29 ≤ l.val
    · simp [hlo, isCore]
    · simp [hlo, isCore]; omega

def coreEquiv16 : Fin ticket16.t ≃
    {l : Fin ticket16.n // isCore (addr.atTail (lab roster 16 v16) (ticket16.owner l)) = true} where
  toFun i := ⟨ticket16.core i, (coreTest16 _).mpr i.isLt⟩
  invFun l := ⟨l.val.val, (coreTest16 _).mp l.property⟩
  left_inv _i := Fin.ext rfl
  right_inv _l := Subtype.ext (Fin.ext rfl)

private theorem packet15 (l : Fin (mass 15)) : addr.packet (lab roster 15 l) = 30 := by
  let f : (Σ g, Fin (mass g)) → ℕ :=
    fun p => 2*p.1.val + if p.2.val < coreWidth p.1 + tailWidth p.1 then 0 else 1
  calc
    _ = f ⟨15,l⟩ := congrArg f (localMark 15 l)
    _ = 30 := by
      change 2 * (↑(15 : Fin 17) : ℕ) +
        (if l.val < coreWidth 15 + tailWidth 15 then 0 else 1) = 30
      have hh : l.val < 28+14 := l.isLt
      simp only [show coreWidth 15 = 28 by decide, show tailWidth 15 = 14 by decide, if_pos hh]; rfl

private theorem tailLabel15 (l : Fin (mass 15)) :
    addr.tail (lab roster 15 l) = if 28 ≤ l.val then some (l.val-28+1) else none := by
  let f : (Σ g, Fin (mass g)) → Option ℕ :=
    fun p => if coreWidth p.1 ≤ p.2.val ∧ p.2.val < coreWidth p.1 + tailWidth p.1
      then some (p.2.val-coreWidth p.1+1) else none
  calc
    _ = f ⟨15,l⟩ := congrArg f (localMark 15 l)
    _ = _ := by
      change (if coreWidth 15 ≤ l.val ∧ l.val < coreWidth 15+tailWidth 15
        then some (l.val-coreWidth 15+1) else none) = _
      have hh : l.val < 28+14 := l.isLt
      simp only [show coreWidth 15 = 28 by decide, show tailWidth 15 = 14 by decide, hh, and_true]

theorem tail15 : addr.tail (lab roster 15 v15) = some 13 := by
  rw [tailLabel15]
  decide +kernel

private theorem labelEq15 (l : Fin (mass 15)) :
    lab roster 15 l = lab roster 15 v15 ↔ l = v15 := by
  constructor
  · intro hh
    apply Fin.ext
    have hv := congrArg Fin.val hh
    change start 15+l.val = start 15+v15.val at hv
    omega
  · rintro rfl
    rfl

theorem cover15 (l : Fin ticket15.n) (n : ℕ) (V : Coords 17)
    (hl : addr.atTail (lab roster 15 v15) (ticket15.owner l) = .tail n V) (hn : n < 13) :
    ∃ p, ticket15.earlier p = l := by
  change Fin 42 at l
  rw [owner15 l, SplitAddress.atTail, packet15 l, packet15 v15] at hl
  simp only [labelEq15 l, ne_self_iff_false, or_false] at hl
  by_cases hlv : l = v15
  · rw [if_pos hlv] at hl
    contradiction
  · rw [if_neg hlv, tailLabel15] at hl
    by_cases hlo : 28 ≤ l.val
    · rw [if_pos hlo] at hl
      have he : l.val - 28 + 1 = n := (TailRole.tail.inj hl).1
      refine ⟨⟨l.val - 28, by change l.val - 28 < 12; omega⟩, Fin.ext ?_⟩
      change 28+(l.val-28) = l.val
      omega
    · rw [if_neg hlo] at hl
      contradiction

theorem coreTest15 (l : Fin ticket15.n) :
    isCore (addr.atTail (lab roster 15 v15) (ticket15.owner l)) = true ↔ l.val < 28 := by
  change Fin 42 at l
  rw [owner15 l, SplitAddress.atTail, packet15 l, packet15 v15]
  simp only [labelEq15 l, ne_self_iff_false, or_false]
  by_cases hlv : l = v15
  · rw [if_pos hlv, hlv]; decide +kernel
  · rw [if_neg hlv, tailLabel15]
    by_cases hlo : 28 ≤ l.val
    · simp [hlo, isCore]
    · simp [hlo, isCore]; omega

def coreEquiv15 : Fin ticket15.t ≃
    {l : Fin ticket15.n // isCore (addr.atTail (lab roster 15 v15) (ticket15.owner l)) = true} where
  toFun i := ⟨ticket15.core i, (coreTest15 _).mpr i.isLt⟩
  invFun l := ⟨l.val.val, (coreTest15 _).mp l.property⟩
  left_inv _i := Fin.ext rfl
  right_inv _l := Subtype.ext (Fin.ext rfl)

#print axioms ink16
#print axioms ink15
#print axioms cover16
#print axioms cover15
#print axioms coreEquiv16
#print axioms coreEquiv15
end
end RectangularH3.SmallWide.Split188.Seat37
