import HigherActualCoreFibreNormalized1732Relink1328
import HigherActualRawGSPacket1732Relink1328

namespace RectangularH3.LowDeficit
open Module Matrix MvPolynomial RectangularH3.FiveCorePoles.Cotangent
open RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal

/-- Direct physical consumer of the nonzero fibre of the HIGHER §3
selected core. It extends this core, keeps the marked owner rows,
and constructs GS in the original affine variables. -/
theorem higher_actual_core_fibre_raw_GS1732
    {I J K : Type} [Fintype I] [DecidableEq I]
    {Z : Type} {n k B E a b r f : ℕ} (hn : 0 < n) {m : Fin n → ℕ}
    (F : I → (Fin B → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (own : Fin 3 → I)
    (core : Basis K ℂ (LinearMap.ker (higherRowSum F)))
    (hCore : ∀ j, ∃ (x : I → ℂ) (u : Fin B → ℂ), (core j).val = thirdPureRow x u)
    (hOnto : Function.Surjective (higherRowSum F))
    (base : (Σ s, Fin (m s)) → I → ℂ) (sy : (Σ s, Fin (m s)) → Fin k → ℂ)
    (scalar : Basis (Fin k ⊕ (Σ s, Fin (m s))) ℂ ((I ⊕ Fin n) → Fin k → ℂ))
    (mark : Fin k ↪ I) [Fintype J] [DecidableEq (Fin k ⊕ J)]
    (e : Fin k ⊕ J ≃ I ⊕ Fin n)
    (he : ∀ i, e (.inl i) = .inl (mark i))
    (hM : ∀ j, scalar (.inl j) =
      thirdPureRow (Pi.single (.inl (mark j)) 1) (Pi.single j 1))
    (hB : ∀ q : Σ s, Fin (m s), scalar (.inr q) =
      thirdPureRow (Pi.single (.inr q.1) 1 + Sum.elim (base q) (fun _ => 0)) (sy q))
    (slot : ∀ s, Fin (m s) × Fin 3 ↪ Fin B)
    (hF : Function.Surjective
      (of fun i t => F (own t.1) (Pi.single t.2 1) i : Matrix (Fin E) (Fin 3 × Fin B) ℂ).mulVec)
    (ex : Fin k ⊕ J ≃ Fin a) (ey : Fin k ⊕ Fin B ≃ Fin b)
    (hDim : r+E = a*b) (hEF : (a-1)+(b-1)+f = E)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : 0 < k) (pa : Fin a) (pb : Fin b)
    (vars : ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ↪ Z)
    (Q : MvPolynomial (Fin k × Fin E × Fin f) ℂ)
    (P : MvPolynomial (HigherCellAtom (Fin k) J (Fin B) E) ℂ)
    (hRead : ∀ z : HigherCellAtom (Fin k) J (Fin B) E → ℂ, eval z P ≠ 0 →
      ∃ N : Fin k → Matrix (Fin E) (Fin f) ℂ,
        eval (fun t => N t.1 t.2.1 t.2.2) Q ≠ 0 ∧
        ∀ i, LinearMap.range (N i).mulVecLin =
          LinearMap.ker (higherRetainedRows (fun x j => z (x,j)) i).mulVecLin)
    (g : Fin k → (Fin B → ℂ) ≃ₗ[ℂ] (Fin B → ℂ))
    (R : MvPolynomial (HigherScalarCell1600 (Fin k) J E) ℂ)
    (hR : R ≠ 0)
    (hFibre : ∀ s, eval s R = eval (fun (q,t) => match q with
      | .inl (i,j) => F (mark i) (g i (Pi.single j 1)) t
      | .inr v => s (v,t)) P) :
    Nonempty (HigherActualRawGS1732 pa pb vars Q) := by
  classical
  obtain ⟨G,C,hQonto,hRawHit,K',Bn,emb,hMn,hPn⟩ :=
    higher_actual_core_fibre_normalized1732 hn F own core hCore hOnto base sy scalar mark e he
      hM hB slot hF P g R hR hFibre
  exact higher_actual_normalized_to_GS_packet1732 G C hQonto Bn emb hMn hPn
    ex ey hDim hEF ha hb hk pa pb vars Q P hRead g hRawHit

#print axioms higher_actual_core_fibre_raw_GS1732
end RectangularH3.LowDeficit
