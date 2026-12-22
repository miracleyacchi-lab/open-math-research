import EarlyActiveGate0338
import Plateau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RectangularH3.EarlyTransport46
open RectangularH3.Backwards107
open scoped BigOperators Nat
private def u : Fin 7 → ℕ := fun i => (#[0,4,3,0,5,2,3] : Array ℕ)[i.val]!
private def M (m : ℕ) (i : Fin 7) : ℕ := m-1+u i
private def d : Fin 7 → Fin 5 := fun i => (#[1,4,0,2,4,2,0] : Array (Fin 5))[i.val]!
private def ρ : Fin 7 ≃ Fin 7 where
  toFun i := (#[4,0,5,6,3,1,2] : Array (Fin 7))[i.val]!
  invFun i := (#[1,5,6,4,0,2,3] : Array (Fin 7))[i.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem legal : ∀ i,i≠ρ i ∧ finRotate 7 i≠ρ i := by decide +kernel

/-- Every inequality consumed by the active donor permutation is purely
arithmetic in the affine owner sizes. No physical rank check is enumerated. -/
private def budget (m : ℕ) : Prop :=
  (∑ i,M m i)=7*m+10 ∧
  (∀ i,(d i).val+1≤M m i) ∧
  (∀ g,M m g≤2*m+1) ∧
  (∀ g,M m g+M m ((finRotate 7).symm g)<2*m+10) ∧
  (∀ g,2*m+1≤M m g+M m ((finRotate 7).symm g)) ∧
  (∀ i,(d i).val=M m i+M m (finRotate 7 i)-(2*m+1)) ∧
  (∀ g,2*(d (ρ.symm g)).val+1≤2*m+10-(M m g+M m ((finRotate 7).symm g))) ∧
  (∀ g,let i := ρ.symm g
       let t := 2*m+10-(M m g+M m ((finRotate 7).symm g))
       ((d i).val+1)*((M m i+t-1)/t)≤2*m+1-M m g) ∧
  (∀ g,let i := ρ.symm g
       let t := 2*m+10-(M m g+M m ((finRotate 7).symm g))
       ((((2*m+1-M m g)*t : ℕ):ℤ)-((7*m+10-M m g-M m ((finRotate 7).symm g):ℕ):ℤ))≤
          (((d i).val*M m i:ℕ):ℤ))

private theorem certs (x : Fin 14) : budget (13+x.val) := by
  unfold budget
  revert x
  decide +kernel

private theorem rank_exact (m : ℕ) (hm : 13≤m) (hu : m≤26) :
    expected 7 (2*m+1) (2*m+10)=7*m+10 := by
  unfold expected
  rw [show 7+(2*m+1)+(2*m+10)-2=4*m+16 by omega]
  apply (ceil_eq_iff (show 0<4*m+16 by omega) (show 0<7*m+10 by omega)).mpr
  rw [show 7*m+10-1=7*m+9 by omega]
  constructor <;> nlinarith only [hm,hu]

/-- The same actual cyclic packet allocation specializes on this whole
rank stratum interval; a single physical construction is used. -/
theorem active_hit_odd_t4_a7l10_window0338 {m : ℕ} (hm : 13≤m) (hu : m≤26) :
    activePermutationHit0338 7 (2*m+1) (2*m+10) := by
  unfold activePermutationHit0338
  rw [rank_exact m hm hu]
  let x : Fin 14 := ⟨m-13,by omega⟩
  have he : 13+x.val=m := by dsimp [x]; omega
  have hb := certs x
  rw [he] at hb
  obtain ⟨hR,hp,hmB,hct,hfull,hw,hs,hslot,hx⟩ := hb
  have hd (i : Fin 7) : activeWidth0338 (M m) (2*m+1) i=(d i).val :=
    (hw i).symm
  refine ⟨M m,ρ,hR,legal,?_,hmB,hct,hfull,?_,?_,?_⟩
  · simpa only [hd] using hp
  · simpa only [hd] using hs
  · simpa only [hd] using hslot
  · simpa only [hd] using hx

theorem grid_odd_t4_a7l10_window0338 {m : ℕ} (hm : 13≤m) (hu : m≤26) :
    GridSpan 7 (2*m+1) (2*m+10) (expected 7 (2*m+1) (2*m+10)) :=
  grid_of_active_gate0338 (by decide) (active_hit_odd_t4_a7l10_window0338 hm hu)
#print axioms active_hit_odd_t4_a7l10_window0338
#print axioms grid_odd_t4_a7l10_window0338
end RectangularH3.EarlyTransport46
