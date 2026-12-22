import EarlyActivePerm0338
import ThirdOfficialAfterRestored387Ends

namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46

def activeWidth0338 {a : ℕ} (M : Fin a→ℕ) (b : ℕ) (i : Fin a) : ℕ :=
  M i+M (finRotate a i)-b

/-- Actual arithmetic one-packet-per-source active-permutation gate.
There is no geometry or field rank hypothesis in this witness. -/
def ActivePermutationGate0338 (a b c r : ℕ) : Prop :=
  ∃ M : Fin a→ℕ, ∃ ρ : Fin a ≃ Fin a,
    (∑ i,M i)=r ∧
    (∀ i,i≠ρ i ∧ finRotate a i≠ρ i) ∧
    (∀ i,activeWidth0338 M b i+1≤M i) ∧
    (∀ g,M g≤b) ∧
    (∀ g,M g+M ((finRotate a).symm g)<c) ∧
    (∀ g,b≤M g+M ((finRotate a).symm g)) ∧
    (∀ g,2*activeWidth0338 M b (ρ.symm g)+1≤c-(M g+M ((finRotate a).symm g))) ∧
    (∀ g,let i:=ρ.symm g
         let t:=c-(M g+M ((finRotate a).symm g))
         (activeWidth0338 M b i+1)*((M i+t-1)/t)≤b-M g) ∧
    (∀ g,let i:=ρ.symm g
         let t:=c-(M g+M ((finRotate a).symm g))
         (((b-M g)*t : ℕ):ℤ)-((r-M g-M ((finRotate a).symm g):ℕ):ℤ)≤
           ((activeWidth0338 M b i*M i : ℕ):ℤ))

theorem grid_of_active_gate0338 {a b c r : ℕ} (ha : 3≤a)
    (H : ActivePermutationGate0338 a b c r) : GridSpan a b c r := by
  obtain ⟨M,ρ,hR,hleg,hp,hm,ht,hfull,hs,hslot,hx⟩:=H
  exact grid_of_active_permutation0338 ha M hR (fun i=>i) (activeWidth0338 M b)
    ρ hleg hp hm ht hfull (fun _=>rfl) hs hslot hx

def activePermutationHit0338 : Scope :=
  fun a b c => ActivePermutationGate0338 a b c (expected a b c)

theorem valid_active_permutation0338 : Valid activePermutationHit0338 := by
  intro a b c hs hp
  exact grid_of_active_gate0338 (by have:=hs.first;omega) hp

#print axioms grid_of_active_gate0338
#print axioms valid_active_permutation0338
end RectangularH3.Backwards107
