import HigherActualTwoContactPhysical

namespace RectangularH3.LowDeficit
open RectangularH3.FiveCorePoles.Cotangent Module LinearMap

variable {I S U W : Type*}
  [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S] [DecidableEq U]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- The HIGHER two-contact comparison, with the actual private record F fixed.
Use only distinct off-diagonal free cells, setting both marked radial cells to
zero. The required budget is the dimension after quotienting out the fixed
private cells, not the dimension of an independently sampled ambient record. -/
theorem higher_two_fixed_core_comparison
    (F : (Bool ⊕ I) → (U → ℂ) →ₗ[ℂ] W) :
    let R := Submodule.span ℂ (Set.range (fun q : Bool × U => F (.inl q.1) (Pi.single q.2 1)))
    ∀ (_budget : finrank ℂ (W ⧸ R) ≤ Fintype.card (TwoContactCells I S)),
      ∃ C : (Bool ⊕ I) → ((Bool ⊕ S) → ℂ) →ₗ[ℂ] W,
        (∀ b, C (.inl b) (Pi.single (.inl b) 1) = 0) ∧
        ∀ ell : W →ₗ[ℂ] ℂ,
          (∀ b x u v, ell (higher_t0_quotient F C
            (higher_t0_pair_tangent (.inl b) (Pi.single (.inl b) 1) x u v)) = 0) →
          ell = 0 := by
  classical
  dsimp only
  intro budget
  let R := Submodule.span ℂ (Set.range (fun q : Bool × U => F (.inl q.1) (Pi.single q.2 1)))
  let d := finrank ℂ (W ⧸ R)
  let B := Module.finBasis ℂ (W ⧸ R)
  let e : Fin d ↪ TwoContactCells I S :=
    (Fin.castLEEmb budget).trans (Fintype.equivFin (TwoContactCells I S)).symm.toEmbedding
  let pick : Fin d ↪ (Bool ⊕ I) × (Bool ⊕ S) :=
    (e.trans higherTwoContactCell).trans (Function.Embedding.subtype _)
  choose w hw using fun i => R.mkQ_surjective (B i)
  let value := Function.extend pick w (fun _ => 0)
  have hval (i : Fin d) : value (pick i) = w i :=
    Function.Injective.extend_apply pick.injective _ _ _
  let C (r : Bool ⊕ I) := Fintype.linearCombination ℂ (fun s : Bool ⊕ S => value (r,s))
  have hC (r : Bool ⊕ I) (s : Bool ⊕ S) : C r (Pi.single s 1) = value (r,s) := by
    simp [C,Fintype.linearCombination_apply_single]
  refine ⟨C,?_,?_⟩
  · intro b
    rw [hC]
    have hn : ((Sum.inl b,Sum.inl b) : (Bool ⊕ I) × (Bool ⊕ S)) ∉ Set.range pick := by
      rintro ⟨i,hi⟩
      exact (higherTwoContactCell (e i)).property ⟨b,hi⟩
    exact Function.extend_apply' _ _ _ hn
  · intro ell hell
    have annih := higher_two_physical_common_normal F C ell hell
    have hR : R ≤ LinearMap.ker ell := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨b,j⟩,rfl⟩
      exact LinearMap.mem_ker.mpr (annih (.inl (.inl (b,.inr j))))
    have hf (q : TwoContactCells I S) : ell (value (higherTwoContactCell q).val) = 0 := by
      rcases q with ((⟨b,j⟩|⟨i,b⟩)|b)
      · have he := annih (.inl (.inl (b,.inl j)))
        change ell (C (.inl b) (Pi.single (.inr j) 1)) = 0 at he
        rw [hC] at he
        exact he
      · have he := annih (.inl (.inr (i,b)))
        change ell (C (.inr i) (Pi.single (.inl b) 1)) = 0 at he
        rw [hC] at he
        exact he
      · have he := annih (.inr b)
        change ell (C (.inl b) (Pi.single (.inl (!b)) 1)) = 0 at he
        rw [hC] at he
        exact he
    let Q := R.liftQ ell hR
    have hQ (i : Fin d) : Q (B i) = 0 := by
      rw [← hw i]
      change ell (w i) = 0
      rw [← hval]
      exact hf (e i)
    have hzero : Q = 0 := by
      apply B.ext
      intro i
      exact hQ i
    exact LinearMap.ext (fun a => DFunLike.congr_fun hzero (R.mkQ a))

#print axioms higher_two_fixed_core_comparison
end RectangularH3.LowDeficit
