import PacketFilledSection

namespace RectangularH3.Packet.Overflow
open Matrix MvPolynomial
noncomputable section
variable {V : Type*} {k m : ℕ}

/-- A common denominator, also when each evaluation has a different
anchor row. The kernel vector may have been scaled polynomially:
its scale cancels in the anchored correction. -/
def filledDen (D : MvPolynomial V ℂ) (W : Fin m → MvPolynomial V ℂ)
    (anc : Fin m → Fin m) : MvPolynomial V ℂ :=
  D * ∏ p, W (anc p)

def anchoredNum (R : Matrix (Fin m) (Fin k) (MvPolynomial V ℂ))
    (W : Fin m → MvPolynomial V ℂ) (anc : Fin m → Fin m)
    (p j : Fin m) (i : Fin k) : MvPolynomial V ℂ :=
  (R j i * W (anc p) - R (anc p) i * W j) *
    ∏ q ∈ Finset.univ.erase p, W (anc q)

theorem anchored_evaluation
    (R : Matrix (Fin m) (Fin k) (MvPolynomial V ℂ))
    (D : MvPolynomial V ℂ) (W : Fin m → MvPolynomial V ℂ) (anc : Fin m → Fin m)
    (w : V → ℂ) (hD : eval w D ≠ 0) (hW : ∀ p, eval w (W (anc p))≠0)
    (p j : Fin m) (i : Fin k) :
    eval w (anchoredNum R W anc p j i) / eval w (filledDen D W anc) =
      (eval w (R j i) / eval w D) -
      (eval w (R (anc p) i) / eval w D) / eval w (W (anc p)) * eval w (W j) := by
  have hprod : (∏ q ∈ Finset.univ.erase p, eval w (W (anc q))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => hW q
  simp only [anchoredNum,filledDen,map_mul,map_sub,map_prod]
  rw [← Finset.prod_erase_mul _ (fun q => eval w (W (anc q))) (Finset.mem_univ p)]
  field_simp [hprod,hD,hW p]

theorem filledDen_nonzero (D : MvPolynomial V ℂ) (W : Fin m → MvPolynomial V ℂ)
    (anc : Fin m → Fin m) (w : V → ℂ)
    (hD : eval w D ≠ 0) (hW : ∀ p, eval w (W (anc p))≠0) :
    eval w (filledDen D W anc) ≠ 0 := by
  simp only [filledDen,map_mul,map_prod]
  exact mul_ne_zero hD (Finset.prod_ne_zero_iff.mpr fun p _ => hW p)

#print axioms anchored_evaluation
end
end RectangularH3.Packet.Overflow
