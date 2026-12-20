import FiveCoreActualSharedInput

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix MvPolynomial RectangularH3.Contact
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {a : ℕ} {n r h : G → ℕ}

def physicalRowChart {K : Type*}
    (P : Matrix (Fin H) (Fin a × Fin b) K) (i : Fin a) : Matrix (Fin H) (Fin b) K :=
  P.submatrix id (fun j => (i,j))

/-- FIVECORE uses one set of complex factors for *all* conditions:
every ordered pair, every radial pivot, and every selected row-image
injection. Local receipts for the three families may be different. -/
theorem shared_physical_pair_pivot_rows {σ : Type*}
    (x : ∀ s, Fin (r s) → Fin a → MvPolynomial σ ℂ)
    (y : ∀ s, Fin (r s) → Fin (n s) → MvPolynomial σ ℂ)
    (e : ∀ s, Fin (r s) ⊕ Fin (h s) ≃ Fin a × Fin (n s))
    (selected : Fin a → Prop) :
    let X := fun (z : σ → ℂ) g ν i => eval z (x g ν i)
    let Y := fun (z : σ → ℂ) g ν j => eval z (y g ν j)
    let P := fun (z : σ → ℂ) g => physicalBlockChart (X z g) (Y z g) (e g)
    (∀ s t, ∃ z, Function.Injective (physicalPairMatrix (X z) (Y z) (P z) selected s t).mulVec) →
    (∀ s, ∃ z, (physicalPivotBlock (X z s) (Y z s) (e s)).det ≠ 0) →
    (∀ s i, selected i → ∃ z, Function.Injective (physicalRowChart (P z s) i).mulVec) →
    ∃ z, (∀ s t, Function.Injective (physicalPairMatrix (X z) (Y z) (P z) selected s t).mulVec) ∧
      (∀ s, (physicalPivotBlock (X z s) (Y z s) (e s)).det ≠ 0) ∧
      (∀ s i, selected i → Function.Injective (physicalRowChart (P z s) i).mulVec) := by
  classical
  intro X Y P hp hb hr
  let PP := fun g => physicalBlockChart (x g) (y g) (e g)
  have hpair (p : G × G) :
      Generic (fun z => Function.Injective (physicalPairMatrix (X z) (Y z) (P z)
        selected p.1 p.2).mulVec) := by
    let D := (physicalPairOver x y PP selected p.1 p.2)ᵀ
    have hmap (z : σ → ℂ) : D.map (eval z) =
        (physicalPairMatrix (X z) (Y z) (P z) selected p.1 p.2)ᵀ := by
      dsimp only [D]
      rw [Matrix.transpose_map,physicalPairPolynomial_eval x y e selected p.1 p.2]
    have H : ∃ z : σ → ℂ, Function.Surjective (D.map (eval z)).mulVec := by
      obtain ⟨z,hz⟩ := hp p.1 p.2
      exact ⟨z, by rw [hmap]; exact physical_transpose_surj_of_inj _ hz⟩
    exact (generic_surjective D H).mono (fun z H => by
      rw [hmap] at H
      exact physical_inj_of_transpose_surj _ H)
  have hpiv (s : G) :
      Generic (fun z => (physicalPivotBlock (X z s) (Y z s) (e s)).det ≠ 0) := by
    let B := physicalPivotBlock (x s) (y s) (e s)
    have hmap (z : σ → ℂ) : eval z B.det = (physicalPivotBlock (X z s) (Y z s) (e s)).det := by
      rw [(eval z).map_det]
      change ((physicalPivotBlock (x s) (y s) (e s)).map (eval z)).det = _
      rw [physicalPivotBlock_map]
    obtain ⟨z,hz⟩ := hb s
    have hn : B.det ≠ 0 := by
      intro H
      apply hz
      rw [← hmap,H,map_zero]
    exact ⟨B.det,hn,fun z H => by rwa [hmap] at H⟩
  have hrows (p : G × Fin a) :
      Generic (fun z => selected p.2 → Function.Injective (physicalRowChart (P z p.1) p.2).mulVec) := by
    by_cases hs : selected p.2
    · let D := (physicalRowChart (PP p.1) p.2)ᵀ
      have he (z : σ → ℂ) : D.map (eval z) = (physicalRowChart (P z p.1) p.2)ᵀ := by
        change (physicalRowChart ((PP p.1).map (eval z)) p.2)ᵀ = _
        dsimp only [PP]
        rw [physicalBlockChart_map]
      have H : ∃ z : σ → ℂ, Function.Surjective (D.map (eval z)).mulVec := by
        obtain ⟨z,hz⟩ := hr p.1 p.2 hs
        exact ⟨z, by rw [he]; exact physical_transpose_surj_of_inj _ hz⟩
      exact (generic_surjective D H).mono (fun z H _ => by
        rw [he] at H
        exact physical_inj_of_transpose_surj _ H)
    · exact ⟨1,one_ne_zero,fun _ _ H => (hs H).elim⟩
  have HI : Infinite ℂ := Infinite.of_injective (fun i : ℕ => (i : ℂ)) Nat.cast_injective
  obtain ⟨z,H₁,H₂,H₃⟩ :=
    ((generic_forall hpair).and ((generic_forall hpiv).and (generic_forall hrows))).nonempty
  exact ⟨z,fun s t => H₁ (s,t),H₂,fun s i => H₃ (s,i)⟩

#print axioms shared_physical_pair_pivot_rows
end RectangularH3.FiveCorePoles.Cotangent
