import SplitFixedFrame160
import SplitTicket159
import SplitRosterPilot158
import Mathlib.LinearAlgebra.Vandermonde

namespace RectangularH3.SmallWide.Split160.Pilot09
open RectangularH3.Packet RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split160
open Matrix
noncomputable section

def donor : Fin 15 := 13
def evalLabel : Fin (m donor) := ⟨16,by decide⟩
def earlyLabel : Fin (m donor) := ⟨15,by decide⟩

/-- Receipt (receiver,seat)=(0,9), exactly: eval 529, pure source 528,
13 genuine core combinations, and distinct ordinary completion labels
147--158. The last list spans two physical owners, not a merged donor. -/
def completion (j : Fin 12) : Fin 593 := ⟨147+j.val,by have := j.isLt; omega⟩

theorem literal_physical_labels :
    (roster ⟨donor,evalLabel⟩).val=529 ∧ (roster ⟨donor,earlyLabel⟩).val=528 := by
  simp [donor,evalLabel,earlyLabel]
  decide

theorem literal_paints :
    address.ink (roster ⟨donor,evalLabel⟩)=axis 0 ∧
    address.atTail (roster ⟨donor,evalLabel⟩) (roster ⟨donor,earlyLabel⟩)=.tail 1 (axis 0) ∧
    address.tail (roster ⟨donor,evalLabel⟩)=some 2 := by
  have hc : paint donor evalLabel=0 := by decide +kernel
  have he : paint donor earlyLabel=0 := by decide +kernel
  have hv : core donor≤evalLabel.val ∧ evalLabel.val<core donor+tails donor := by decide +kernel
  have hl : core donor≤earlyLabel.val ∧ earlyLabel.val<core donor+tails donor := by decide +kernel
  change (withSplitAddress roster core tails paint).ink (roster ⟨donor,evalLabel⟩)=axis 0 ∧
    (withSplitAddress roster core tails paint).atTail
      (roster ⟨donor,evalLabel⟩) (roster ⟨donor,earlyLabel⟩)=.tail 1 (axis 0) ∧
    (withSplitAddress roster core tails paint).tail (roster ⟨donor,evalLabel⟩)=some 2
  rw [split_paint_at,hc,split_earlier_tail_role_read roster core tails paint donor
    evalLabel earlyLabel (by decide) hv hl,he,split_tail_at,if_pos hv]
  exact ⟨rfl,rfl,rfl⟩

def unit : Fin 2 ↪ Fin 40 where
  toFun t := ⟨16-t.val,by omega⟩
  inj' := by
    intro t u h
    have ht := t.isLt
    have hu := u.isLt
    have hh := congrArg Fin.val h
    change 16-t.val=16-u.val at hh
    exact Fin.ext (by omega)

/-- All ten tail labels are first in this one frame, followed by four
core labels. This E can be reused at every tail evaluation of owner 13. -/
def fixed : Fin 14 ↪ Fin 40 where
  toFun t := ⟨if t.val<10 then 15+t.val else t.val-10,by have := t.isLt; split <;> omega⟩
  inj' := by
    intro t u h
    have ht := t.isLt
    have hu := u.isLt
    have hh := congrArg Fin.val h
    change (if t.val<10 then 15+t.val else t.val-10)=
      (if u.val<10 then 15+u.val else u.val-10) at hh
    apply Fin.ext
    split at hh <;> split at hh <;> omega

def survivor : Fin 13 ↪ Fin 14 :=
  ⟨Fin.succ,Fin.succ_injective _⟩

def seed : Matrix (Fin 40) (Fin 26) ℂ := fun i j => (i.val:ℂ)^j.val

theorem seed_det (e : Fin 26 ↪ Fin 40) : (seed.submatrix e id).det≠0 := by
  let x : Fin 40 → ℂ := fun i => i.val
  have h : Function.Injective x := fun i j hw => Fin.ext (Nat.cast_injective hw)
  change (Matrix.vandermonde (x ∘ e)).det≠0
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (h.comp e.injective)

/-- The genuine thirteen tail combinations and the two unit coefficient
vectors are independent in this exact pilot's owner-13 coordinate space.
No finite numerical rank check or independently chosen product is used. -/
theorem literal_donor13_slot09 :
    ∃ E : Fin 26 ⊕ Fin 14 ≃ Fin 40,
      (∀ j, outPart E j=fixed j) ∧
      (∀ t : Fin 13, donorFrame E seed (survivor t) 15=0) ∧
      LinearIndependent ℂ (Sum.elim (fun j => (Pi.single (unit j) (1:ℂ) : Fin 40 → ℂ))
        (fun t => coreMask 15 (donorFrame E seed (survivor t)))) := by
  let C : Fin 14 ↪ Fin 40 := Fin.castLEEmb (by decide)
  obtain ⟨E,hE⟩ := packet_pivot_equiv97 (show 26+14=40 by decide) fixed
  obtain ⟨E₀,hE₀⟩ := packet_pivot_equiv97 (show 26+14=40 by decide) C
  refine ⟨E,hE,?_,slot_fixed_frame_independent seed E E₀ (seed_det _)
    (seed_det _) 15 ?_ unit ?_ survivor⟩
  · intro t
    have he : outPart E 0=15 := hE 0
    rw [← he]
    change clearedDonor E seed (Pi.single (survivor t) 1) (outPart E 0)=0
    rw [clearedDonor_values]
    have ht : (0:Fin 14)≠survivor t := by
      intro h
      have hh := congrArg Fin.val h
      change 0=t.val+1 at hh
      omega
    simp [Pi.single_eq_of_ne ht]
  · intro j
    rw [hE₀]
    change j.val<15
    exact j.isLt.trans (by decide)
  · intro j
    change 15≤16-j.val
    have := j.isLt
    omega

#print axioms literal_physical_labels
#print axioms literal_paints
#print axioms literal_donor13_slot09
end
end RectangularH3.SmallWide.Split160.Pilot09

