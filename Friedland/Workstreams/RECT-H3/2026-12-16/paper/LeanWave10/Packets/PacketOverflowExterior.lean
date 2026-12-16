import PacketOverflowPullback

namespace RectangularH3.Packet.Overflow
open Matrix MvPolynomial
noncomputable section
variable {n b c k l m : ℕ}
abbrev Exterior (n b c : ℕ) := Fin n × (Fin b ⊕ Fin c)

def coordinates (P : Matrix (Fin k) (Fin b) ℂ)
    (Q : Matrix (Fin l ⊕ Fin m) (Fin c) ℂ)
    (ti : Raw n k l m) : MvPolynomial (Exterior n b c) ℂ :=
  match ti with
  | (t,.inl i) => ∑ j, C (P i j) * X (t,.inl j)
  | (t,.inr i) => ∑ j, C (Q i j) * X (t,.inr j)

theorem coordinates_surj (P : Matrix (Fin k) (Fin b) ℂ)
    (Q : Matrix (Fin l ⊕ Fin m) (Fin c) ℂ)
    (hP : Function.Surjective P.mulVec) (hQ : Function.Surjective Q.mulVec) :
    Function.Surjective (fun p : Exterior n b c → ℂ => fun i => eval p (coordinates P Q i)) := by
  intro p
  choose y hy using fun t : Fin n => hP (fun i => p (t,.inl i))
  choose z hz using fun t : Fin n => hQ (fun i => p (t,.inr i))
  refine ⟨fun ti => Sum.elim (y ti.1) (z ti.1) ti.2,?_⟩
  funext ⟨t,i⟩
  rcases i with i|i
  · have hh := congrFun (hy t) i
    rw [Matrix.mulVec_apply_eq_sum] at hh
    simpa [coordinates, map_sum] using hh
  · have hh := congrFun (hz t) i
    rw [Matrix.mulVec_apply_eq_sum] at hh
    simpa [coordinates, map_sum] using hh

/-- Quotient and incoming extractor are jointly onto: after lifting the
quotient target, correct the incoming coordinate inside the quotient kernel. -/
theorem third_onto (Q : Matrix (Fin l) (Fin c) ℂ) (E : Matrix (Fin m) (Fin c) ℂ)
    (hQ : Function.Surjective Q.mulVec)
    (hE : ∀ v, ∃ z, Q.mulVec z=0 ∧ E.mulVec z=v) :
    Function.Surjective (Matrix.of (Sum.elim (fun i => Q i) (fun i => E i))).mulVec := by
  intro v
  obtain ⟨z,hz⟩ := hQ (fun i => v (.inl i))
  obtain ⟨w,h₁,h₂⟩ := hE ((fun i => v (.inr i)) - E.mulVec z)
  refine ⟨z+w,?_⟩
  funext i
  rcases i with i|i
  · change Q.mulVec (z+w) i = v (.inl i)
    rw [Matrix.mulVec_add,hz,h₁,add_zero]
  · change E.mulVec (z+w) i = v (.inr i)
    rw [Matrix.mulVec_add,h₂,add_sub_cancel]

theorem extractor_kernel (Q : Matrix (Fin l) (Fin c) ℂ)
    (E : Matrix (Fin m) (Fin c) ℂ) (Z : Matrix (Fin c) (Fin m) ℂ)
    (hq : Q*Z=0) (he : E*Z=1) :
    ∀ v, ∃ z, Q.mulVec z=0 ∧ E.mulVec z=v := by
  intro v
  refine ⟨Z.mulVec v, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec,hq,Matrix.zero_mulVec]
  · rw [Matrix.mulVec_mulVec,he,Matrix.one_mulVec]

theorem raw_exterior_chart (D : Fin f → Fin k → Fin m → ℂ)
    (u : Fin f → Fin k) (v : Fin f → Fin m)
    (hD : Function.Surjective (Matrix.of (fun i j => D i (u j) (v j))).mulVec)
    (hn : k*l+f≤n) (P : Matrix (Fin k) (Fin b) ℂ)
    (Q : Matrix (Fin l) (Fin c) ℂ) (E : Matrix (Fin m) (Fin c) ℂ)
    (hP : Function.Surjective P.mulVec) (hQ : Function.Surjective Q.mulVec)
    (hE : ∀ v, ∃ z, Q.mulVec z=0 ∧ E.mulVec z=v) :
    Chart (fun p : Exterior n b c → ℂ =>
      Function.Surjective ((tests D).map
        (eval (fun ti => eval p (coordinates P
          (Matrix.of (Sum.elim (fun i => Q i) (fun i => E i))) ti)))).mulVec) :=
  chart_pullback _ (coordinates_surj _ _ hP (third_onto Q E hQ hE))
    (exterior_chart D u v hD hn)

/-- The literal prescribed-demand statement in fixed raw exterior-label
coordinates. The same coefficients cancel the ordinary block exactly. -/
theorem raw_demand (D : Fin f → Fin k → Fin m → ℂ)
    (u : Fin f → Fin k) (v : Fin f → Fin m)
    (hD : Function.Surjective (Matrix.of (fun i j => D i (u j) (v j))).mulVec)
    (hn : k*l+f≤n) (P : Matrix (Fin k) (Fin b) ℂ)
    (Q : Matrix (Fin l) (Fin c) ℂ) (E : Matrix (Fin m) (Fin c) ℂ)
    (Z : Matrix (Fin c) (Fin m) ℂ)
    (hP : Function.Surjective P.mulVec) (hQ : Function.Surjective Q.mulVec)
    (hZ₀ : Q*Z=0) (hZ₁ : E*Z=1) :
    Chart (fun p : Exterior n b c → ℂ =>
      let y := fun t i => (P.mulVec (fun j => p (t,.inl j))) i
      let z₀ := fun t i => (Q.mulVec (fun j => p (t,.inr j))) i
      let z₁ := fun t i => (E.mulVec (fun j => p (t,.inr j))) i
      ∀ d : Fin f → ℂ, ∃ q : Fin n → ℂ,
        (∀ i j, ∑ t, y t i * z₀ t j * q t = 0) ∧
        (∀ i, ∑ t, (∑ j, ∑ v, D i j v * (y t j * z₁ t v)) * q t = d i)) := by
  apply (raw_exterior_chart D u v hD hn P Q E hP hQ
      (extractor_kernel Q E Z hZ₀ hZ₁)).mono
  intro p hs
  dsimp only
  intro d
  obtain ⟨q,h₀,h₁⟩ := extra_from_dependencies D _ hs d
  refine ⟨q,?_,?_⟩
  · simpa [coordinates, Matrix.mulVec_apply_eq_sum, map_sum] using h₀
  · simpa [coordinates, Matrix.mulVec_apply_eq_sum, map_sum] using h₁

#print axioms raw_exterior_chart
#print axioms raw_demand
end
end RectangularH3.Packet.Overflow
