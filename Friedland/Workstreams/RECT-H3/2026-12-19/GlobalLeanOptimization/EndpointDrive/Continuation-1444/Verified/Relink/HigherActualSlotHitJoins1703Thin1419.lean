import HigherActualScalarFibreHit1624Relink1328
import HigherActualMarkedSpareScalarJoin1600Thin1419
import HigherActualSlotLoadEval1552Thin1419

namespace RectangularH3.LowDeficit
open Module Matrix MvPolynomial RectangularH3.FiveCorePoles.Cotangent

/-- Consume the nonzero scalar fibre using the *same* load of the physical
marked kernel basis. No separate witness for the nonzero record or
replacement of the original spare labels is introduced. -/
theorem higher_actual_slot_hit_joins1703
    {I J K : Type} [Fintype I] [DecidableEq I]
    {n k B E : ℕ} (hn : 0 < n) {m : Fin n → ℕ}
    (F : I → (Fin B → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (own : Fin 3 → I)
    (core : Basis K ℂ (LinearMap.ker (higherRowSum F)))
    (hCore : ∀ j, ∃ (x : I → ℂ) (u : Fin B → ℂ), (core j).val = thirdPureRow x u)
    (base : (Σ s, Fin (m s)) → I → ℂ) (sy : (Σ s, Fin (m s)) → Fin k → ℂ)
    (scalar : Basis (Fin k ⊕ (Σ s, Fin (m s))) ℂ ((I ⊕ Fin n) → Fin k → ℂ))
    (mark : Fin k ↪ I) (other : J ↪ I ⊕ Fin n)
    (sep : ∀ i j, other i ≠ .inl (mark j))
    (hM : ∀ j, scalar (.inl j) =
      thirdPureRow (Pi.single (.inl (mark j)) 1) (Pi.single j 1))
    (hB : ∀ q : Σ s, Fin (m s), scalar (.inr q) =
      thirdPureRow (Pi.single (.inr q.1) 1 + Sum.elim (base q) (fun _ => 0)) (sy q))
    (slot : ∀ s, Fin (m s) × Fin 3 ↪ Fin B)
    (hF : Function.Surjective
      (of fun i t => F (own t.1) (Pi.single t.2 1) i : Matrix (Fin E) (Fin 3 × Fin B) ℂ).mulVec)
    (R : MvPolynomial (HigherScalarCell1600 (Fin k) J E) ℂ)
    (s₀ : HigherScalarCell1600 (Fin k) J E → ℂ) (hs₀ : eval s₀ R ≠ 0) :
    ∃ (G : I ⊕ Fin n → (Fin B → ℂ) →ₗ[ℂ] (Fin E → ℂ))
      (C : I ⊕ Fin n → (Fin k → ℂ) →ₗ[ℂ] (Fin E → ℂ)),
      (∀ i, G (.inl i) = F i) ∧
      (eval (fun (q,e) => match q with
        | .inl (i,j) => C (other i) (Pi.single j 1) e
        | .inr l => C (.inl (mark l.val.1)) (Pi.single l.val.2 1) e) R ≠ 0) ∧
      ∃ (K' : Type) (B' : Basis K' ℂ (LinearMap.ker (higher_t0_quotient G C)))
        (emb : Fin k ↪ K'),
        (∀ j, (B' (emb j)).val =
          (0,thirdPureRow (Pi.single (.inl (mark j)) 1) (Pi.single j 1))) ∧
        ∀ t, ∃ (x : I ⊕ Fin n → ℂ) (u : Fin B → ℂ) (y : Fin k → ℂ),
          (B' t).val = (thirdPureRow x u,thirdPureRow x y) := by
  classical
  let M : Fin k ↪ I ⊕ Fin n := mark.trans ⟨Sum.inl,Sum.inl_injective⟩
  let L : Matrix (Fin E) (Fin 3 × Fin B) ℂ := fun i t => F (own t.1) (Pi.single t.2 1) i
  let A : (Σ s, Fin (m s)) → Matrix (Fin E) (Fin 3 × Fin B) ℂ :=
    fun q i t => ∑ s, base q s • F s (Pi.single t.2 1) i
  obtain ⟨scale,_,z,hZ,_,hHit⟩ :=
    higher_actual_scalar_fibre_hit1624 M other sep scalar hM slot L A hF R s₀ hs₀
  let sAt (i : ℕ) : Fin n := if hh : i < n then ⟨i,hh⟩ else ⟨0,hn⟩
  have hsAt (s : Fin n) : sAt s.val = s := dif_pos s.isLt
  let S (i : ℕ) := Fin (m (sAt i)) × Fin 3
  let vec (i : ℕ) (j : S i) := (higherReserveSlotValue z (sAt i)).col j
  let owner (i : ℕ) (j : S i) := own j.2
  let tslot (q : Σ s, Fin (m s)) (l : Fin 3) : S q.1.val :=
    (Fin.cast (congrArg m (hsAt q.1).symm) q.2,l)
  have ht (q : Σ s, Fin (m s)) (l : Fin 3) :
      vec q.1.val (tslot q l) = (higherReserveSlotValue z q.1).col (q.2,l) := by
    have hv (s t : Fin n) (h : s = t) (j : Fin (m s)) :
        (higherReserveSlotValue z t).col (Fin.cast (congrArg m h) j,l) =
          (higherReserveSlotValue z s).col (j,l) := by
      cases h
      rfl
    exact hv q.1 (sAt q.1.val) (hsAt q.1).symm q.2
  obtain ⟨G,hG,_,K',B',emb,hMarks,hPure⟩ :=
    higher_actual_marked_spare_scalar_join1600 F S owner vec n
      (fun i _ => hZ (sAt i)) scale core hCore scalar mark
      (fun j => Pi.single j 1) Sigma.fst sy base own tslot (fun _ _ => rfl) hM hB
  let β (q : Σ s, Fin (m s)) :=
    ∑ l, (scale • F (own l) (vec q.1.val (tslot q l)) +
      ∑ i, base q i • F i (vec q.1.val (tslot q l)))
  let C := higher_t0_load_row scalar β
  have hh : (fun q j => eval z (slotPrescriptionPolynomial (fun q => scale • L + A q) (q,j))) = β := by
    funext q j
    simp only [β,ht]
    exact higher_actual_slot_load_eval1552 F own base scale z q j
  refine ⟨G,C,hG,?_,K',B',emb,hMarks,hPure⟩
  rw [hh] at hHit
  convert hHit using 1
  apply congrArg (fun f => eval f R)
  funext t
  rcases t with ⟨⟨i,j⟩ | l,e⟩ <;> rfl

#print axioms higher_actual_slot_hit_joins1703
end RectangularH3.LowDeficit
