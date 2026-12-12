import ResearchVerification.Friedland.SquareH2.ReducedCompactFactors

/-! Extensional equality of a flat factor array from bounded pointwise
lookups. The proof does not compute the entire flattened array. -/
namespace ResearchVerification.Friedland.SquareH2.ReducedFactorLookupTransport
open EvenLiteralCertificate ReducedCompactFactors
variable {r m : ℕ}

theorem flat_eq_of_valueAt (f : Fin r → Fin m → ℤ) (a : Array ℤ)
    (hs : a.size=r*m)
    (h : ∀ t : Fin r, ∀ j : Fin m, valueAt a m t.val j.val=f t j) :
    flat f=a := by
  apply Array.ext
  · simp only [flat,Array.size_ofFn,hs]
  · intro i hi ha
    let k : Fin (r*m) := ⟨i,by simpa only [flat,Array.size_ofFn] using hi⟩
    obtain ⟨⟨t,j⟩,hk⟩ := finProdFinEquiv.surjective k
    have hh := congrArg Fin.val hk
    change j.val+m*t.val=i at hh
    have he : t.val*m+j.val=i := by
      calc
        _ = j.val+m*t.val := by ac_rfl
        _ = i := hh
    have H := (valueAt_flat f t j).trans (h t j).symm
    unfold valueAt at H
    rw [he, getElem?_pos (flat f) i hi, getElem?_pos a i ha] at H
    exact H

/-- Explicit arrays and natural indices avoid elaboration of an
unconstrained GetElem? instance inside a rewrite argument. -/
theorem append_right_at (xs ys : Array ℤ) (i k offset : ℕ)
    (hs : xs.size = k) (hi : k ≤ i) (hsub : i - k = offset) :
    (xs ++ ys)[i]? = ys[offset]? := by
  have H : xs.size ≤ i := by
    rw [hs]
    exact hi
  rw [Array.getElem?_append_right (xs := xs) (ys := ys) (i := i) H, hs, hsub]

#print axioms append_right_at
#print axioms flat_eq_of_valueAt
end ResearchVerification.Friedland.SquareH2.ReducedFactorLookupTransport
