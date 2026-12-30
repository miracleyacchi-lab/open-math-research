import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

/-!
Exact integer exclusion from V24 (49),(50), only the two Q/R rows where
the existing convex sufficient `checkV` is weaker than exact ceiling.
No marked quotient/geometry is asserted.
-/
namespace FAHall2039
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000

def qDelta34 (b l w t : ℕ) : ℕ :=
  if 2*(t-2)≤w then 0 else t-2-(b-1-(l-w))

def qB1 (k w g : ℕ) : ℕ :=
  let j:=min k (1+w/2)
  (w+g)*(k*(k-1)-j*(j-1))

def qB2 (k l E t g : ℕ) : ℕ :=
  k*(k-1)*min (g-((g+(t-1)-1)/(t-1))) (E+2-2*l)

def qB3 (b k m w g : ℕ) : ℕ :=
  (w+g)*k*(k-1-(b-1-m))

def qCost (r c w g : ℕ) : ℕ := 1+r*w-c*(w+g)

def qExactHit (b l E c r t k w g : ℕ) : Bool :=
  let p:=w+g
  let m:=l-w
  let D:=qCost r c w g
  decide (g≤(t-1)*w ∧ p≤E ∧
    D+g*(m-qDelta34 b l w t)≤w*(E-p) ∧
    D+k*m*g≤p*(E-p)+min (qB1 k w g) (min (qB2 k l E t g) (qB3 b k m w g)))

def qExactScan (b l E c r t k : ℕ) : Bool :=
  (List.range (l-1)).all fun w =>
    (List.range (E-l)).all fun g => !(qExactHit b l E c r t k (w+1) (g+1))

theorem qExactReject2039 {b l E c r t k w g D : ℕ}
    (hw:0<w) (wL:w<l) (hg:0<g) (gE:g≤E-l)
    (arm:g≤(t-1)*w) (pe:w+g≤E)
    (cost:1+r*w≤D+c*(w+g))
    (h49:D+g*(l-w-qDelta34 b l w t)≤w*(E-(w+g)))
    (h50:D+k*(l-w)*g≤(w+g)*(E-(w+g))+
      min (qB1 k w g) (min (qB2 k l E t g) (qB3 b k (l-w) w g)))
    (ok:qExactScan b l E c r t k=true) : False := by
  have cmin:qCost r c w g≤D := by unfold qCost; omega
  have row:=List.all_eq_true.mp ok (w-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hw] at row
  have cell:=List.all_eq_true.mp row (g-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hg] at cell
  have hit:qExactHit b l E c r t k w g=true := by
    unfold qExactHit
    dsimp only
    exact decide_eq_true ⟨arm,pe,by omega,by omega⟩
  rw [hit] at cell
  contradiction

/-- Exact same-k arithmetic exceptions to the *relaxed* convex screen.
E=97,L=32 and E=124,L=39, t=4 in both. -/
theorem qExact1618191 : qExactScan 18 32 97 63 191 4 5=true := by
  decide +kernel

theorem qExact2021296 : qExactScan 21 39 124 93 296 4 5=true := by
  decide +kernel

#print axioms qExactReject2039
#print axioms qExact1618191
#print axioms qExact2021296
end FAHall2039
