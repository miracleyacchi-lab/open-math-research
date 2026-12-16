import SteinerHeadBudget26
import Mathlib.Tactic.Ring

namespace RectangularH3.ShortPencil.Steiner

def firstBose (t : ℕ) := 6*((t+2)/6)+3
def firstSkolem (t : ℕ) := 6*(max 1 ((t+4)/6))+1
def firstHead (t : ℕ) := min (firstBose t) (firstSkolem t)

theorem first_head_ge (t : ℕ) : t≤firstHead t := by
  unfold firstHead firstBose firstSkolem
  omega

theorem first_head_admissible (t : ℕ) : AdmissibleHead (firstHead t) := by
  unfold AdmissibleHead firstHead firstBose firstSkolem
  omega

theorem first_head_le {t u : ℕ} (h : t≤u) (hu : AdmissibleHead u) : firstHead t≤u := by
  rcases (admissible_head_iff u).mp hu with ⟨n,hn,rfl⟩ | ⟨n,rfl⟩
  · unfold firstHead firstBose firstSkolem; omega
  · unfold firstHead firstBose firstSkolem; omega

def minPairPlanes (c : ℕ) := if c%3=0 then 0 else 3-c%3

def maxTriplePlanes (c : ℕ) := (c-2*minPairPlanes c)/3

def minTriplePlanes (c : ℕ) := c%2

def maxPairPlanes (c : ℕ) := (c-3*minTriplePlanes c)/2

def cheapMix (c p q : ℕ) : ℕ × ℕ :=
  if 3*p≤2*q then (maxPairPlanes c,minTriplePlanes c)
  else (minPairPlanes c,maxTriplePlanes c)

theorem cheapMix_repr {c p q : ℕ} (hc : c≠1) :
    c=2*(cheapMix c p q).1+3*(cheapMix c p q).2 := by
  simp only [cheapMix,minPairPlanes,maxTriplePlanes,minTriplePlanes,maxPairPlanes]
  split_ifs <;> omega

/-- Among all exact decompositions into 2- and 3-planes, choose the better
endpoint in the lattice; the sign of a single exchange (three pairs for
two triples) decides which one. -/
theorem cheapMix_min {c p q u v : ℕ} (h : c=2*u+3*v) :
    (cheapMix c p q).1*p+(cheapMix c p q).2*q≤u*p+v*q := by
  unfold cheapMix
  split_ifs with hl
  · let k := v/2
    have ha : maxPairPlanes c=u+3*k := by unfold maxPairPlanes minTriplePlanes; dsimp [k]; omega
    have hb : v=minTriplePlanes c+2*k := by unfold minTriplePlanes; dsimp [k]; omega
    simp only [ha]
    calc
      _ = u*p+minTriplePlanes c*q+k*(3*p) := by ring
      _ ≤ u*p+minTriplePlanes c*q+k*(2*q) := Nat.add_le_add_left (Nat.mul_le_mul_left k hl) _
      _ = _ := by rw [hb]; ring
  · let k := u/3
    have ha : u=minPairPlanes c+3*k := by unfold minPairPlanes; dsimp [k]; split <;> omega
    have hb : maxTriplePlanes c=v+2*k := by unfold maxTriplePlanes minPairPlanes; dsimp [k]; split <;> omega
    simp only [hb]
    calc
      _ = minPairPlanes c*p+v*q+k*(2*q) := by ring
      _ ≤ minPairPlanes c*p+v*q+k*(3*p) := Nat.add_le_add_left (Nat.mul_le_mul_left k (by omega)) _
      _ = _ := by rw [ha]; ring

theorem cheapMix_iff {c p q r : ℕ} :
    (c≠1 ∧ (cheapMix c p q).1*p+(cheapMix c p q).2*q≤r) ↔
      ∃ u v, c=2*u+3*v ∧ u*p+v*q≤r := by
  constructor
  · exact fun ⟨hc,h⟩ => ⟨_,_,cheapMix_repr hc,h⟩
  · rintro ⟨u,v,h,h'⟩
    exact ⟨by omega,(cheapMix_min h).trans h'⟩

#print axioms first_head_admissible
#print axioms cheapMix_iff
end RectangularH3.ShortPencil.Steiner
