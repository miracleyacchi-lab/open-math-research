import BinRows28

namespace RectangularH3.Four.Bins.Shape
noncomputable section
open scoped BigOperators
variable {b k l m D J : ℕ} [NeZero m]
variable (H : Shape b k l m D J) (t : Fin m → ℂ) (hi : Function.Injective t)

def value (m l j : ℕ) (x : ℂ) (p : Fin k) := hit m l j p * x ^ degree m l j p
def arm (j : ℕ) (p : Fin k) : Seat b k l m J → ℂ
  | .inl x => seed t l j p (H.index (.inl x))
  | .inr _ => 0

def voice (p : Fin k) : Seat b k l m J → ℂ
  | .inl _ => 0
  | .inr ⟨j,r⟩ => coeff j.val p r

def read {I : Type*} [Fintype I] (v f : I → ℂ) : ℂ := ∑ i, v i*f i

include hi in
theorem arm_eval (j : ℕ) (hj : width k l m j ≤ initial b l m J)
    (p : Fin k) (i : Fin m) :
    read (H.middle t i) (H.arm t j p) = col t i 0 * value m l j (t i) p := by
  rw [value,← seed_eval t hi]
  apply Fintype.sum_of_injective H.index H.index_inj
  · intro s hs
    have hb : initial b l m J ≤ s.val := by
      by_contra! hn
      exact hs ⟨.inl ⟨s.val,hn⟩,Fin.ext rfl⟩
    rw [seed_support t hi _ _ (hj.trans hb),mul_zero]
  · rintro (x|⟨r,y⟩)
    · rfl
    · have hs : width k l m j ≤ (H.index (.inr ⟨r,y⟩)).val := by
        rw [index_block]
        have := lead b l m J r
        omega
      rw [seed_support t hi _ _ hs]
      rfl

def extract (j : Fin J) (x : ℂ) (P : Seat b k l m J → ℂ) : ℂ :=
  ∑ i, row t (H.marker j) i * diff (length m l) (t i) x * read (H.middle t i) P

include hi in
omit [NeZero m] in
theorem pulse_eval (j : Fin J) (x : ℂ) (P : Seat b k l m J → ℂ) :
    H.extract t j x P = ∑ s, pulse (length m l) (H.marker j) (H.index s) x * P s := by
  simp only [extract,read,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [←completed t hi _ _ _ _ (H.long_enough j),Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by rw [middle]; ring)

include hi in
theorem arm_silent (j : Fin J) (x : ℂ) (p : Fin k) :
    H.extract t j x (H.arm t (J+1) p)=0 := by
  rw [H.pulse_eval t hi]
  apply Finset.sum_eq_zero
  rintro (s|s) _
  · by_cases h : s.val+1 < initial b l m J
    · rw [H.guard j s h,zero_mul]
    · have he : width k l m (J+1)≤(H.index (.inl s)).val := by
        rw [index_seed]
        have := H.initial_room.2.1
        omega
      rw [arm,seed_support t hi _ _ he,mul_zero]
  · rw [arm,mul_zero]

include hi in
omit [NeZero m] in
theorem voice_eval (j : Fin J) (x : ℂ) (p : Fin k) :
    H.extract t j x (voice p) = x^slack k l m j.val * value m l j.val x p := by
  rw [H.pulse_eval t hi,value,←coefficient_eval H.positive, Finset.mul_sum]
  let f : Fin (width k l m j.val) → Seat b k l m J := fun r => .inr ⟨j,r⟩
  have hf : Function.Injective f := by
    intro r s h
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
  symm
  apply Fintype.sum_of_injective f hf
  · rintro (s|⟨r,y⟩) hs
    · rw [voice,mul_zero]
    · have hr : r≠j := by intro e;subst r;exact hs ⟨y,rfl⟩
      rw [H.isolate j r hr,zero_mul]
  · intro r
    dsimp only [f]
    rw [H.signal,voice]
    ring

#print axioms arm_eval
#print axioms arm_silent
#print axioms voice_eval
end
end RectangularH3.Four.Bins.Shape
