import CenteredBlockSpan84

namespace RectangularH3.Centered.AmbientCharge
noncomputable section
variable {a : ℕ} {K E : Fin a → ℕ}

/-- Exact coefficient certificates for supported physical rows.
The finite certificate tests their literal receiving coordinates,
not a labelling of unrelated local vectors. -/
theorem receiver_top_of_basis_certificate {J : Type*} [Fintype J]
    (S : Submodule ℂ (Slots K E → ℂ)) (g : Fin a)
    (rows : J → Slots K E → ℂ)
    (hrows : ∀ j, rows j∈S ⊓ blockSupported g)
    (coeff : Receiver (K:=K) (E:=E) g → J → ℂ)
    (pivots : ∀ p q, (∑ j, coeff p j * rows j ⟨g,q⟩) = if p=q then 1 else 0) :
    (S ⊓ blockSupported g).map (restrictReceiver g)=⊤ := by
  classical
  let U := S ⊓ blockSupported g
  let T := U.map (restrictReceiver g)
  let row p := ∑ j, coeff p j • rows j
  have basis_mem (p : Receiver (K:=K) (E:=E) g) :
      (fun q : Receiver (K:=K) (E:=E) g => if p=q then (1:ℂ) else 0)∈T := by
    apply Submodule.mem_map.mpr
    refine ⟨row p, U.sum_mem (fun j _ => U.smul_mem _ (hrows j)), ?_⟩
    funext q
    change (∑ j, coeff p j • rows j) ⟨g,q⟩ = _
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using pivots p q
  change T = ⊤
  apply top_unique
  intro v _
  have h : (∑ p, v p • (fun q => if p=q then (1:ℂ) else 0))∈T :=
    T.sum_mem fun p _ => T.smul_mem _ (basis_mem p)
  have eq : (∑ p, v p • (fun q => if p=q then (1:ℂ) else 0)) = v := by
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  exact eq ▸ h

#print axioms receiver_top_of_basis_certificate
end
end RectangularH3.Centered.AmbientCharge
