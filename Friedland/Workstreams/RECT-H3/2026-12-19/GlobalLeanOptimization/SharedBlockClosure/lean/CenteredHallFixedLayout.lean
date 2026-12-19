import CenteredHallRosterSlots
import CenteredFloorRoster
import Mathlib.Data.Finset.Max

open scoped BigOperators
namespace RectangularH3.Centered
open FloorRoster

def hallOwner {a : ℕ} (ha : 0<a) (g : Fin a) (s : ℤ) : Fin a :=
  hallResidue a ha ((g.val:ℤ)+s)

def hallOwnerWidth {a : ℕ} (r b : ℕ) (g : Fin a) : ℕ := b-size r g

def hallOwnerDegree {a : ℕ} (ha : 0<a) (r b : ℕ) (g : Fin a) : ℕ :=
  size r g+size r (hallOwner ha g 1)-b

def hallReceiverHeight {a : ℕ} (ha : 0<a) (r c : ℕ) (g : Fin a) : ℕ :=
  c-size r g-size r (hallOwner ha g (-1))

def hallRawDemand {a : ℕ} (ha : 0<a) (r b c : ℕ) (g : Fin a) : ℕ :=
  hallOwnerWidth r b g*hallReceiverHeight ha r c g-(r-size r g-size r (hallOwner ha g (-1)))

def hallLiteralSupply {a : ℕ} (ha : 0<a) (r b : ℕ) (g : Fin a) : ℕ :=
  size r g*hallOwnerDegree ha r b g

def hallDemandSlack {a : ℕ} (ha : 0<a) (r b c : ℕ) : ℕ :=
  (rosterHallTotal ha (hallLiteralSupply ha r b) -
    rosterHallTotal ha (hallRawDemand ha r b c)).toNat

def hallLiteralDemand {a : ℕ} (ha : 0<a) (r b c : ℕ) (g : Fin a) : ℕ :=
  hallRawDemand ha r b c g + size (hallDemandSlack ha r b c) g

/-- Canonical scan uses only two columns of prefix values, not any
transportation matrix. The shift below is the least allowed shift. -/
def hallLeastShift {a : ℕ} (ha : 0<a) (S D : Fin a→ℕ) (w : ℕ) : ℤ :=
  let Q := rosterHallTotal ha S
  let s := hallLift a ha (rosterHallPrefix ha S) Q
  let d := hallLift a ha (rosterHallPrefix ha D) Q
  ((Finset.univ : Finset (Fin a)).image
    (fun j => s j.val - d ((j.val:ℤ)+w))).max'
      (Finset.image_nonempty.mpr ⟨⟨0,ha⟩,Finset.mem_univ _⟩)

theorem hallLeastShift_lower {a : ℕ} (ha : 0<a) (S D : Fin a→ℕ) (w : ℕ) (j : Fin a) :
    let Q := rosterHallTotal ha S
    hallLift a ha (rosterHallPrefix ha S) Q j.val ≤
      hallLift a ha (rosterHallPrefix ha D) Q ((j.val:ℤ)+w)+hallLeastShift ha S D w := by
  dsimp only
  have hh := Finset.le_max'
    ((Finset.univ : Finset (Fin a)).image
      (fun i => hallLift a ha (rosterHallPrefix ha S) (rosterHallTotal ha S) i.val -
        hallLift a ha (rosterHallPrefix ha D) (rosterHallTotal ha S) ((i.val:ℤ)+w)))
    _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  change _ ≤ hallLeastShift ha S D w at hh
  omega

/-- The upper prefix bound alone certifies the canonical shift. This
    leaves only one integer check per owner, not one per cut or edge. -/
theorem hallShiftCheck_of_upper {a : ℕ} (ha : 0<a) (S D : Fin a→ℕ) (w : ℕ)
    (upper : ∀ j : Fin a,
      hallLift a ha (rosterHallPrefix ha D) (rosterHallTotal ha S) j.val+
          hallLeastShift ha S D w ≤
        hallLift a ha (rosterHallPrefix ha S) (rosterHallTotal ha S) j.val) :
    hallRosterShiftCheck ha S D w (hallLeastShift ha S D w)=true := by
  apply decide_eq_true
  exact fun i => ⟨hallLeastShift_lower ha S D w i,upper i⟩

/-- In coordinates with the receiver origin shifted by 2, an offset in
    [0,w] denotes exactly one of the original physical target blocks. -/
theorem hallOwner_two_legal {a : ℕ} (ha : 0<a) (i : Fin a) (w : ℕ)
    (hw : w+2<a) (d : Fin (w+1)) :
    hallOwner ha i (2+(d.val:ℤ)) ≠ i ∧
    hallOwner ha i (2+(d.val:ℤ)) ≠ hallOwner ha i 1 := by
  have hdp : ((d.val:ℤ)+2)<a := by exact_mod_cast (show d.val+2<a by omega)
  have h₁ : (0:ℤ)≤d.val := Int.natCast_nonneg _
  have hperiod (x y : ℤ) (h : hallResidue a ha x=hallResidue a ha y) :
      (a:ℤ)∣x-y := by
    have ex := hallLift_rep a ha x
    have ey := hallLift_rep a ha y
    rw [h] at ex
    refine ⟨x/(a:ℤ)-y/(a:ℤ),?_⟩
    linear_combination ex-ey
  constructor
  · intro he
    have hd := hperiod ((i.val:ℤ)+(2+(d.val:ℤ))) i.val
      (he.trans (hallResidue_coe_fin ha i).symm)
    have hn' : (a:ℤ)∣2+(d.val:ℤ) := by simpa using hd
    have hle := Int.le_of_dvd (show 0<2+(d.val:ℤ) by omega) hn'
    omega
  · intro he
    have hd := hperiod ((i.val:ℤ)+(2+(d.val:ℤ))) ((i.val:ℤ)+1) he
    have hn' : (a:ℤ)∣1+(d.val:ℤ) := by
      convert hd using 1
      ring
    have hle := Int.le_of_dvd (show 0<1+(d.val:ℤ) by omega) hn'
    omega

#print axioms hallShiftCheck_of_upper
#print axioms hallOwner_two_legal
end RectangularH3.Centered
