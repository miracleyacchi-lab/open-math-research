import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Basic

namespace RectangularH3.LowDeficit
set_option maxRecDepth 13000
set_option maxHeartbeats 10000000

/-- The smallest admissible c for the original script's floor interval. -/
def higherFiniteLo (a b E : ℕ) : ℕ :=
  let L := a+b-2
  max (L+1) ((a*b-E-1)*L/(E+1)+1)

def higherFiniteHi (a b E : ℕ) : ℕ :=
  let L := a+b-2
  min ((a-1)*(b-1)-1) ((a*b-E)*L/E)

/-- Guards in formats(65,350). Computations of c bounds are exact,
not an external certificate of geometric rank. -/
def higherFiniteActive (a b E : ℕ) : Bool :=
  let L := a+b-2
  let f := E-L
  decide (9≤a ∧ a≤b ∧ 65≤b ∧ b<350 ∧ 2*b<E ∧ E≤3*b ∧
    9<f ∧ L+2*f<f*f ∧ higherFiniteLo a b E ≤ higherFiniteHi a b E)

/-- HIGHER §§2–3 with the original integer denominators (LOWDEFICIT).
The condition controlling (3) is checked by adding both negative terms
to the other side; Nat subtraction cannot hide a negative left side. -/
def higherCandidate (a b E c k t : ℕ) : Prop :=
  let L := a+b-2
  let f := E-L
  let D := c-L
  let den := L*f*D
  let C₁ := E*E*D
  let C₂ := E*f*D+c*L*L
  let C₃ := L*f*D+f*f*c+L*L*D
  let C := max C₁ (max C₂ C₃)
  let Csmall := if L≤f ∧ E≤(b-1)*(k+1) then
    min C (max C₁ ((E+L)*f*D+L*L*f)) else C
  let W := a+k-3
  let Cbig := if L≤f ∧ L^3+W*f*f ≤ f*D*L+W*L*L then C₁ else C
  let B := b-k
  let h := (E-t+B-1)/B
  let p := max k (max (h+(h-1)*(k-h)) (t-k+1))
  let T := B/h
  3≤k ∧ k≤a ∧ 2*k-2<b ∧ 0<B ∧ t≤a+k-2 ∧ t≤E ∧
    2≤h ∧ p<a ∧ k≤T ∧ (a-1)*k-t≤(a-p)*T ∧ t≤p*k-k ∧
    C₁≤k*den ∧ Csmall≤k*den ∧
    (E≤2*(L-1) ∨ Cbig*(b-k+1)≤k*den*(b-2*k+2))

instance (a b E c k t : ℕ) : Decidable (higherCandidate a b E c k t) :=
  by unfold higherCandidate; infer_instance

/-- Only (k,t) are supplied by regeneration. Every inequality is checked
again by Lean, and all admissible formats are covered by the active guard. -/
def higherFiniteAccept (hints : List (ℕ × ℕ)) (a b E : ℕ) : Bool :=
  !higherFiniteActive a b E ||
    hints.any (fun w => decide (higherCandidate a b E (higherFiniteLo a b E) w.1 w.2))

theorem higher_candidate_of_accept {hints : List (ℕ × ℕ)} {a b E : ℕ}
    (ha : higherFiniteActive a b E = true)
    (hc : higherFiniteAccept hints a b E = true) :
    ∃ k t, higherCandidate a b E (higherFiniteLo a b E) k t := by
  simp only [higherFiniteAccept,ha,Bool.not_true,Bool.false_or,List.any_eq_true] at hc
  obtain ⟨⟨k,t⟩,_,hw⟩ := hc
  exact ⟨k,t,of_decide_eq_true hw⟩

def higher65Hints : List (ℕ × ℕ) :=
  [(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(5,6),(5,7),(5,8),(5,9),(5,10),
    (6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,25),(13,27),(12,26),
    (12,27),(12,28),(12,29),(12,30),(12,31),(12,32),(12,33),(12,20)]

/-- The first actual certificate slice, a=9–12, all 65 deficits.
The other b=65 slices use the very same 28 hints (not one per point). -/
theorem higher_65_accept_9_12 :
    ∀ (a : Fin 4) (e : Fin 65),
      higherFiniteAccept higher65Hints (a.val+9) 65 (e.val+131) = true := by
  decide +kernel

#print axioms higher_candidate_of_accept
#print axioms higher_65_accept_9_12
end RectangularH3.LowDeficit
