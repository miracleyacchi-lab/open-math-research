import HigherActualScalarAtomWitness1600
import HigherActualT0ObstructionHitRelink1300

namespace RectangularH3.LowDeficit
open Module Matrix LinearMap MvPolynomial RectangularH3.FiveCorePoles.Cotangent

/-- The selected retained scalar fibre is hit by the original slots, with
marked diagonals fixed and with the same actual spare maps and loads. -/
theorem higher_actual_scalar_fibre_hit1624
    {G H I A : Type} [Fintype G] [Fintype H] [Fintype A]
    [DecidableEq A] [DecidableEq H] {E B h : ℕ} {m : G → ℕ}
    (mark : H ↪ A) (other : I ↪ A) (sep : ∀ i j, other i ≠ mark j)
    (Bscalar : Basis (H ⊕ (Σ s, Fin (m s))) ℂ (A → H → ℂ))
    (hDiag : ∀ j, Bscalar (.inl j) =
      thirdPureRow (Pi.single (mark j) 1) (Pi.single j 1))
    (slot : ∀ s, Fin (m s) × Fin h ↪ Fin B)
    (F : Matrix (Fin E) (Fin h × Fin B) ℂ)
    (offset : (Σ s, Fin (m s)) → Matrix (Fin E) (Fin h × Fin B) ℂ)
    (hF : Function.Surjective F.mulVec)
    (R : MvPolynomial (HigherScalarCell1600 H I E) ℂ)
    (s₀ : HigherScalarCell1600 H I E → ℂ) (hs₀ : eval s₀ R ≠ 0) :
    ∃ scale : ℂ, scale ≠ 0 ∧ ∃ z : higherReserveVariable G m B h → ℂ,
      (∀ s, LinearIndependent ℂ (higherReserveSlotValue z s).col) ∧
      (∃ Gmap : G → (Fin B → ℂ) →ₗ[ℂ] (Fin E → ℂ), ∀ s j,
        Gmap s ((higherReserveSlotValue z s).col j) =
          scale • (F.submatrix _root_.id (fun x => (j.2,x))).mulVec ((higherReserveSlotValue z s).col j)) ∧
      let C := higher_t0_load_row Bscalar
        (fun j k => eval z (slotPrescriptionPolynomial (fun t => scale • F + offset t) (j,k)))
      eval (fun (q,e) => match q with
        | .inl (i,j) => C (other i) (Pi.single j 1) e
        | .inr k => C (mark k.val.1) (Pi.single k.val.2 1) e) R ≠ 0 := by
  classical
  obtain ⟨atom,v,hI,hCross,hZero,hv⟩ :=
    higher_actual_scalar_atom_witness1600 mark other sep R s₀ hs₀
  let coord (u : A) (j : H) : (A → H → ℂ) →ₗ[ℂ] ℂ :=
    (LinearMap.proj j : (H → ℂ) →ₗ[ℂ] ℂ).comp
      (LinearMap.proj u : (A → H → ℂ) →ₗ[ℂ] (H → ℂ))
  let Q : (A → H → ℂ) →ₗ[ℂ] (Fin E → ℂ) := LinearMap.pi fun e =>
    ∑ u : A, ∑ j : H, v ((u,j),e) • coord u j
  have hQ (u : A) (j : H) (e : Fin E) :
      Q (thirdPureRow (Pi.single u 1) (Pi.single j 1)) e = v ((u,j),e) := by
    simp [Q,coord,thirdPureRow,Pi.single_apply,Finset.sum_ite_eq']
  have hv' : eval (fun x => Q (thirdPureRow (Pi.single x.1.1 1) (Pi.single x.1.2 1)) x.2)
      (rename atom R) ≠ 0 := by simpa only [hQ] using hv
  obtain ⟨scale,hs,z,hz,hg,hHit⟩ := higher_t0_obstruction_hit
    Bscalar slot F offset hF (rename atom R) Q (fun j => by
      funext e
      rw [hDiag,hQ,hZero]
      rfl) hv'
  refine ⟨scale,hs,z,hz,hg,?_⟩
  rw [eval_rename] at hHit
  let C := higher_t0_load_row Bscalar
    (fun j k => eval z (slotPrescriptionPolynomial (fun t => scale • F + offset t) (j,k)))
  have he : (fun x => C x.1.1 (Pi.single x.1.2 1) x.2) ∘ atom =
      (fun (q,e) => match q with
       | .inl (i,j) => C (other i) (Pi.single j 1) e
       | .inr k => C (mark k.val.1) (Pi.single k.val.2 1) e) := by
    funext x
    rcases x with ⟨⟨i,j⟩|k,e⟩
    · simp [hI]
    · simp [hCross]
  change eval ((fun x => C x.1.1 (Pi.single x.1.2 1) x.2) ∘ atom) R ≠ 0 at hHit
  rw [he] at hHit
  exact hHit

#print axioms higher_actual_scalar_fibre_hit1624
end RectangularH3.LowDeficit
