import SpanG59
namespace RectangularH3.G59
noncomputable section
variable {b c : ℕ}
def strip (u : Fin b → ℂ) (v : Fin c → ℂ) : CornerRow b c → ℂ
  | .inl _ => 0
  | .inr (.inl (j,f)) => if f then u j else 0
  | .inr (.inr (e,l)) => if e then v l else 0

def ownStrip (u : Fin b → ℂ) (v : Fin c → ℂ) : CornerRow b c → ℂ
  | .inl _ => 0
  | .inr (.inl (j,f)) => if !f then u j else 0
  | .inr (.inr (e,l)) => if !e then v l else 0

theorem lift_retain (S : Submodule ℂ (CornerRow b c → ℂ))
    (h : ∀ u v, ownStrip u v ∈ S) {f : CornerRow b c → ℂ}
    (hr : retained f ∈ S.map retained) : f ∈ S := by
  obtain ⟨g,hg,he⟩ := hr
  have hh := h (fun j => f (.inr (.inl (j,false))) - g (.inr (.inl (j,false))))
    (fun l => f (.inr (.inr (false,l))) - g (.inr (.inr (false,l))))
  have H := S.add_mem hg hh
  convert H using 1
  funext q
  have heq := congrFun he q
  rcases q with ⟨e,f⟩ | ⟨j,f⟩ | ⟨e,l⟩
  · simpa [retained,retain,ownStrip] using heq.symm
  · cases f
    · simp [ownStrip]
    · simpa [retained,retain,ownStrip] using heq.symm
  · cases e
    · simp [ownStrip]
    · simpa [retained,retain,ownStrip] using heq.symm

theorem exact_difference (S : Submodule ℂ (CornerRow b c → ℂ))
    (ε dt ds dt' ds' : ℂ) (he : ε ≠ 0)
    (h : ∀ u v, ownStrip u v ∈ S)
    (u₀ u u' : Fin b → ℂ) (v₀ v v' : Fin c → ℂ)
    (hy : quotStrip ε dt ds u₀ u v₀ v ∈ S.map retained)
    (hz : quotStrip ε dt' ds' u₀ u' v₀ v' ∈ S.map retained) :
    strip (fun j => (u j-u₀ j)/dt - (u' j-u₀ j)/dt')
      (fun l => (v l-v₀ l)/ds - (v' l-v₀ l)/ds') ∈ S := by
  apply lift_retain S h
  have H := (S.map retained).smul_mem ε⁻¹ ((S.map retained).sub_mem hy hz)
  convert H using 1
  funext q
  rcases q with ⟨e,f⟩ | ⟨j,f⟩ | ⟨e,l⟩
  · cases e <;> cases f <;> simp [retained,retain,strip,quotStrip]
  · cases f <;> simp [retained,retain,strip,quotStrip]
    rw [mul_div_assoc, mul_div_assoc, ← mul_sub, inv_mul_cancel_left₀ he]
  · cases e <;> simp [retained,retain,strip,quotStrip]
    rw [mul_div_assoc, mul_div_assoc, ← mul_sub, inv_mul_cancel_left₀ he]

#print axioms lift_retain
#print axioms exact_difference
end
end RectangularH3.G59
