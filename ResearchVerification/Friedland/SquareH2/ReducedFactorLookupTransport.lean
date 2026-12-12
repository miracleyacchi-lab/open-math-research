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
    rw [he,getElem?_pos _ _ hi,getElem?_pos _ _ ha] at H
    exact H

#print axioms flat_eq_of_valueAt
end ResearchVerification.Friedland.SquareH2.ReducedFactorLookupTransport
