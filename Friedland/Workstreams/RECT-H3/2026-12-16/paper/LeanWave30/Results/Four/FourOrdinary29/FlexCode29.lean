import FlexPulse29

/-! Only the moving projection needs to be silent at the derivative
markers. The other direct projection can use the initial part of the
first derivative block. -/
namespace RectangularH3.Four.Bins.Flex.Order
noncomputable section
open scoped BigOperators
open Shape (initial value read)
variable {b k l m D J : ℕ} (S : Order k l m J) (H : Flex b k l m D J)
    (t : Fin m → ℂ) (hi : Function.Injective t)

def voice (p : Fin k) : S.Seat b → ℂ
  | .inl _ => 0
  | .inr ⟨j,r⟩ => coeff (S.σ j).val p r

def extract (j : Fin J) (x : ℂ) (P : S.Seat b → ℂ) : ℂ :=
  ∑ i, row t (S.marker H j) i * diff (S.size+1) (t i) x * read (S.middle H t i) P

include hi in
theorem pulse_eval (j : Fin J) (x : ℂ) (P : S.Seat b → ℂ) :
    S.extract H t j x P = ∑ s, pulse (S.size+1) (S.marker H j) (S.index H s) x * P s := by
  simp only [extract,Shape.read,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [←completed t hi _ _ _ _ (S.long_enough H j),Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by rw [middle]; ring)

include hi in
theorem voice_eval (j : Fin J) (x : ℂ) (p : Fin k) :
    S.extract H t j x (S.voice p) =
      x^(S.size-width k l m (S.σ j).val) * value m l (S.σ j).val x p := by
  rw [S.pulse_eval H t hi,value,←coefficient_eval H.positive, Finset.mul_sum]
  let f : Fin (width k l m (S.σ j).val) → S.Seat b := fun r => .inr ⟨j,r⟩
  have hf : Function.Injective f := by
    intro r s h
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
  symm
  apply Fintype.sum_of_injective f hf
  · rintro (s|⟨r,y⟩) hs
    · rw [voice,mul_zero]
    · have hr : r≠j := by intro e;subst r;exact hs ⟨y,rfl⟩
      rw [S.isolate H j r hr,zero_mul]
  · intro r
    dsimp only [f]
    rw [S.signal,voice]
    ring

variable [NeZero m]
def arm (j : ℕ) (p : Fin k) (s : S.Seat b) := seed t l j p (S.index H s)

include hi in
theorem active (j : ℕ) (hj : j=J+1 ∨ j=J) (p : Fin k) (i : Fin m) :
    read (S.middle H t i) (S.arm H t j p)=col t i 0 * value m l j (t i) p := by
  rw [value,← seed_eval t hi]
  apply Fintype.sum_of_injective (S.index H) (S.index_inj H)
  · intro s hs
    have ho := S.outside H s hs
    rw [seed_support t hi _ _ (by rcases hj with rfl|rfl <;> omega),mul_zero]
  · intro s
    rfl

include hi in
theorem silent (j : Fin J) (x : ℂ) (p : Fin k) :
    S.extract H t j x (S.arm H t (J+1) p)=0 := by
  rw [S.pulse_eval H t hi]
  apply Finset.sum_eq_zero
  rintro (s|⟨r,y⟩) _
  · rw [S.guard,zero_mul]
  · have he : width k l m (J+1)≤(S.index H (.inr ⟨r,y⟩)).val := by
      rw [index_block]
      have := H.initial_room.2.1
      have := S.lead' b r
      omega
    rw [arm,seed_support t hi _ _ he,mul_zero]

#print axioms active
#print axioms silent
#print axioms voice_eval
end
end RectangularH3.Four.Bins.Flex.Order
