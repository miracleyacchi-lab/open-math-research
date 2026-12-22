import X2NearHornerRootBank1207
import X2EpsilonSameMinor1140
import X2NearZeroPolynomialRead0945

namespace RectangularH3.X2
open Polynomial
open scoped Matrix BigOperators

/-- Same Horner coefficient bank for ordinary and numbered actual
columns. The chosen determinant uses its ordinary polynomial column,
including all high Horner coefficients, not a fit at the endpoint. -/
theorem near_exact_horner_minor1207
    {I J H : Type*} [Fintype I] [Fintype J] [Fintype H] [DecidableEq I] [DecidableEq J]
    {d m : ℕ} (hm : 2 ≤ Fintype.card (Fin m)) (basic : Fin m → H)
    (linked : ℕ → Bool) (x link : ℕ → I → ℂ) (xEnd : I → ℂ)
    (τ lam tag : H → ℂ)
    (hτ : ∀ h, (τ h)^3=1) (hLam : ∀ h, lam h ≠ 0)
    (hTag : Function.Injective tag) (z : H → J → ℂ)
    (hker : Function.Injective (nearZeroOwnerReceiver0945
     (d:=d) linked x link xEnd τ lam z).transpose.mulVec) :
    let S := fun h => C (τ h) - X*C ((3*lam h)⁻¹) + C (tag h)*X^2
    let D := nearRootHorner0922 (S ∘ basic)
    let A := fun j : Fin d => (nearRev0857 d linked (fun _ => (0:ℂ)) (fun _ => 0) (j.val+1)).length+1
    let Cb := fun i => nearCoeff0857 d linked (fun j => x j i) (fun j => link j i)
      (C (x d i) - D 1 * C (xEnd i)) (C (xEnd i))
    let O := fun h i => ∑ n : Fin (Fintype.card (Fin m)), nearHornerPoly1207 D (S h) n.val * Cb i n.val
    ∃ (R : Fin d → H → I → ℂ[X]) (pick : I × J ↪ H ⊕ (Fin d × H)) (ε : ℂ),
      (∀ j h i, (S h^3-1)*Cb i (A j) + S h^2*Cb i (A j-1) + S h*Cb i (A j-2) + Cb i (A j-3) =
        X^(d-j.val+1)*R j h i) ∧
      let M : Matrix (I × J) (H ⊕ (Fin d × H)) ℂ[X] :=
        fun ij => Sum.elim (fun h => O h ij.1 * C (z h ij.2))
          (fun p => R p.1 p.2 ij.1*C (((τ p.2)^2)⁻¹)*C (z p.2 ij.2))
      M.map (Polynomial.eval 0) = nearZeroOwnerReceiver0945 linked x link xEnd τ lam z ∧
      ε ≠ 0 ∧ Function.Injective (fun h => (S h).eval ε) ∧
      (M.submatrix id pick).det.eval 0 ≠ 0 ∧ (M.submatrix id pick).det.eval ε ≠ 0 ∧
      Function.Injective (M.map (Polynomial.eval ε)).transpose.mulVec := by
  intro S D A Cb O
  let o₀ := fun i => C (x d i) - D 1 * C (xEnd i)
  let o₁ := fun i => C (xEnd i)
  obtain ⟨R,hR⟩ := near_all_rows0857 d linked x link o₀ o₁ τ lam tag hτ hLam
  let M : Matrix (I × J) (H ⊕ (Fin d × H)) ℂ[X] :=
    fun ij => Sum.elim (fun h => O h ij.1 * C (z h ij.2))
      (fun p => R p.1 p.2 ij.1*C (((τ p.2)^2)⁻¹)*C (z p.2 ij.2))
  have hOrd (h : H) (i : I) : (O h i).eval 0 = x d i + τ h * xEnd i := by
    have he := near_horner_bank_origin1207 d linked (fun j => x j i) (fun j => link j i)
      (xEnd i) D (S h) (Fintype.card (Fin m)) hm
    have hs : (S h).eval 0 = τ h := by simp [S]
    simpa only [O,Cb,hs] using he
  have hread : M.map (Polynomial.eval 0) = nearZeroOwnerReceiver0945 linked x link xEnd τ lam z :=
    near_zero_polynomial_read0945 linked x link xEnd τ lam z O R hOrd (fun j h i => (hR j h i).2)
  obtain ⟨pick,hd₀,ε,hε,hs,hdε,hfull⟩ :=
    near_epsilon_same_minor1140 M τ lam tag hTag (by rw [hread]; exact hker)
  have hS (h : H) : S h = chainSlope0245 (τ h) (lam h) (tag h) := by
    simp only [S,chainSlope0245,chainSlopeDelta0245,neg_div,one_div,map_neg]
    ring
  refine ⟨R,pick,ε,fun j h i => (hR j h i).1,hread,hε,?_,hd₀,hdε,hfull⟩
  simpa only [hS] using hs

#print axioms near_exact_horner_minor1207
end RectangularH3.X2
