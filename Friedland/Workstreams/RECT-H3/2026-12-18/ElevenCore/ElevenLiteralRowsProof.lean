import ElevenLiteralMatrix

namespace RectangularH3.ElevenCore

/-- Each literal matrix row is a consequence of the original cotangent
equations, including the zero rows in the off-diagonal case. -/
theorem literal_rows_zero (n h m k : ℕ) (diag : Bool)
    (Z : Fin (8*n-h) → Fin 8 → Fin m → F)
    (hz : OrderedKernel n h m k diag Z) :
    (literalMatrix n h m k diag).mulVec
      (fun p : Unknown n h m => Z p.1 p.2.1 p.2.2) = 0 := by
  rcases hz with ⟨hfactor, hfirst, hdiag, hmarked, htail⟩
  funext r
  change (∑ p : Unknown n h m, literalMatrix n h m k diag r p *
    Z p.1 p.2.1 p.2.2) = 0
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rcases r with ⟨s,q⟩ | r
  · simpa [literalMatrix, Finset.sum_ite_eq', Finset.mul_sum] using hfactor s q
  rcases r with ⟨s,w⟩ | r
  · simpa [literalMatrix, Finset.sum_ite_eq', Finset.mul_sum] using hfirst s w
  rcases r with ⟨s,i⟩ | r
  · by_cases hd : diag = true
    · simpa [literalMatrix, hd, Finset.sum_ite_eq', Finset.mul_sum] using hdiag hd s i
    · simp [literalMatrix, hd]
  rcases r with ⟨w,i,z⟩ | ⟨w,i,q,z⟩
  · let ii : Fin 8 := ⟨i.val, by omega⟩
    have hi : ii.val < 6 := i.isLt
    simpa [literalMatrix, ii, Fin.ext_iff, Finset.sum_ite_eq', Finset.mul_sum]
      using hmarked w ii hi z
  · let ii : Fin 8 := ⟨6+i.val, by omega⟩
    have hi : 6 ≤ ii.val := by simp [ii]
    simpa [literalMatrix, ii, Finset.sum_ite_eq', Finset.mul_sum]
      using htail w ii hi q z

#print axioms literal_rows_zero

end RectangularH3.ElevenCore
