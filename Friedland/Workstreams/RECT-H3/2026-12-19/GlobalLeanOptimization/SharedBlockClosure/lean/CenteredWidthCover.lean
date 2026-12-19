import CenteredGroupedWidthRange
import CenteredPairedWidthRange

namespace RectangularH3.Centered.ResidueGridAudit

def WidthMass (a b : Nat) : Prop :=
  ∀ (c : Nat), pairedShape a b c=true →
    ∀ (s : Int), 0≤s ∧ s<(envelopeFor a b c).a →
    (envelopeFor a b c).g∣s →
    let e := envelopeFor a b c
    ∃ rc, indexedReceipt receiptBins (e.phaseKey s)=some rc ∧
      keyOf rc=e.phaseKey s ∧ rc.packet.mass (e.phase s)

structure MassBlock (a : Nat) where
  lo : Nat
  n : Nat
  sound : ∀ b, lo≤b → b<lo+n → WidthMass a b

def MassBlock.ofOld {a lo n : ℕ} (h : checkWidthRange a lo n=true) : MassBlock a :=
  ⟨lo,n,fun _ h₀ h₁ _ hd s hs hg => paired_mass_of_width_range h h₀ h₁ hd s hs hg⟩

def MassBlock.ofNew {a lo n : ℕ} (h : checkGroupedRange a lo n=true) : MassBlock a :=
  ⟨lo,n,fun _ h₀ h₁ _ hd s hs hg => grouped_mass_of_range h h₀ h₁ hd s hs hg⟩

def MassBlock.ofOldWidth {a b : ℕ} (h : checkWidth a b=true) : MassBlock a where
  lo := b
  n := 1
  sound := by
    intro w h₀ h₁
    have : w=b := by omega
    subst w
    intro c hd s hs hg
    exact paired_shape_mass_of_check a b c hd (paired_check_of_width a b c hd h) s hs hg

def massBlockCovers {a : Nat} (b : Nat) (r : MassBlock a) : Bool :=
  decide (r.lo≤b ∧ b<r.lo+r.n)

def massRowCovered (a : Nat) (rs : List (MassBlock a)) : Bool :=
  (List.range (3*a)).all (fun i => rs.any (massBlockCovers (a+i)))

theorem widthMass_of_coveredRow (a b : Nat) (rs : List (MassBlock a))
    (h : massRowCovered a rs=true) (hlo : a≤b) (hhi : b<4*a) : WidthMass a b := by
  have hi : b-a∈List.range (3*a) := List.mem_range.mpr (by omega)
  have hc := List.all_eq_true.mp h _ hi
  have he : a+(b-a)=b := by omega
  change (rs.any (massBlockCovers (a+(b-a))))=true at hc
  rw [he] at hc
  obtain ⟨r,_,hr⟩ := List.any_eq_true.mp hc
  have hr' : r.lo≤b ∧ b<r.lo+r.n := of_decide_eq_true hr
  exact r.sound b hr'.1 hr'.2

theorem paired_mass_of_coveredRows (rows : ∀ a, List (MassBlock a))
    (hrows : ∀ a, 25≤a → a≤47 → massRowCovered a (rows a)=true)
    (a b c : Nat) (hd : pairedShape a b c=true)
    (s : Int) (hs : 0≤s ∧ s<(envelopeFor a b c).a)
    (hgs : (envelopeFor a b c).g∣s) :
    let e := envelopeFor a b c
    ∃ rc, indexedReceipt receiptBins (e.phaseKey s)=some rc ∧
      keyOf rc=e.phaseKey s ∧ rc.packet.mass (e.phase s) := by
  have h := hd
  unfold pairedShape at h
  simp only [decide_eq_true_eq] at h
  exact widthMass_of_coveredRow a b (rows a)
    (hrows a h.1 h.2.1) h.2.2.1 h.2.2.2.1 c hd s hs hgs

#print axioms paired_mass_of_coveredRows
end RectangularH3.Centered.ResidueGridAudit
