import HigherActualScalarSlotIndex1624Light1828Relink1328
import HigherActualOriginalMarks1732Relink1328

namespace RectangularH3.LowDeficit
open Module RectangularH3.FiveCorePoles.Cotangent

/-- Original core owner labels and slot numbering in the same scalar
basis. The row equivalence only names the already constructed owner
rows; it does not choose new physical marks or spare slots. -/
theorem higher_actual_original_slots1759
    {n a k T B : ℕ} (hka : k = 3+n)
    (hp : 3+2*n ≤ a) (hk : k ≤ T)
    (cap : (a-1)*k ≤ (a-(3+2*n))*T) (hT : T ≤ B/3) :
    let I := higherOwnerRows (Bool ⊕ Unit) n
    let S := Fin (a-(3+2*n))
    let er : Fin k ≃ (Bool ⊕ Unit) ⊕ Fin n :=
      Fintype.equivOfCardEq (by simp [hka])
    let mark := er.toEmbedding.trans (higherActualOriginalMarks1732 n)
    ∃ (m : S → ℕ) (base : (Σ s, Fin (m s)) → I → ℂ)
      (sy : (Σ s, Fin (m s)) → Fin k → ℂ)
      (scalar : Basis (Fin k ⊕ (Σ s, Fin (m s))) ℂ ((I ⊕ S) → Fin k → ℂ))
      (slot : ∀ s, Fin (m s) × Fin 3 ↪ Fin B),
      (∀ j, scalar (.inl j) = thirdPureRow
        (Pi.single (.inl (mark j)) 1) (Pi.single j 1)) ∧
      ∀ q : Σ s, Fin (m s), scalar (.inr q) =
        thirdPureRow ((Pi.single (Sum.inr q.1) (1:ℂ) : I ⊕ S → ℂ) + Sum.elim (base q) (fun _ => 0))
          (sy q) := by
  classical
  dsimp only
  let I := higherOwnerRows (Bool ⊕ Unit) n
  let er : Fin k ≃ (Bool ⊕ Unit) ⊕ Fin n := Fintype.equivOfCardEq (by simp [hka])
  let mark : Fin k ↪ I := er.toEmbedding.trans (higherActualOriginalMarks1732 n)
  have hc : (2+2*n)+1 = 3+2*n := by omega
  let ei : I ≃ Fin ((2+2*n)+1) := Fintype.equivOfCardEq (by
    simpa [I,hc] using higher_owner_rows_card1732 n)
  let md := mark.trans ei.toEmbedding
  have hp' : (2+2*n)+1 ≤ a := hc.trans_le hp
  have cap' : (a-1)*k ≤ (a-((2+2*n)+1))*T := by rw [hc]; exact cap
  obtain ⟨m,re,bs,slt,hM,hB,hS⟩ :=
    higher_actual_scalar_slot_index1624 hp' hk cap' hT md
  let S' := Fin (a-((2+2*n)+1))
  let S := Fin (a-(3+2*n))
  let es : S ≃ S' := Fin.castOrderIso (by rw [hc]) |>.toEquiv
  let mu (s : S) := m (es s)
  let et : (Σ s : S, Fin (mu s)) ≃ (Σ s : S', Fin (m s)) := Equiv.sigmaCongrLeft (β:=fun s => Fin (m s)) es
  let z := Equiv.sumCongr ei es
  let K := (Fin (2+2*n) × Fin k) ⊕ (S' × Fin k)
  let base0 : K → Fin ((2+2*n)+1) → ℂ :=
    Sum.elim (fun (r,y) => Pi.single ((md y).succAbove r) 1) (fun _ => 0)
  let y₀ : K → Fin k := Sum.elim Prod.snd Prod.snd
  let base (q : Σ s : S, Fin (mu s)) := base0 (re (et q)) ∘ ei
  let sy (q : Σ s : S, Fin (mu s)) : Fin k → ℂ := Pi.single (y₀ (re (et q))) 1
  let lift : ((Fin ((2+2*n)+1) ⊕ S') → Fin k → ℂ) ≃ₗ[ℂ] ((I ⊕ S) → Fin k → ℂ) :=
    LinearEquiv.funCongrLeft ℂ _ z
  refine ⟨mu,base,sy,(bs.reindex (Equiv.sumCongr (Equiv.refl _) et.symm)).map lift,
    fun s => slt (es s),?_,?_⟩
  · intro j
    simp only [Basis.map_apply,Basis.reindex_apply,Equiv.sumCongr_symm,Equiv.symm_symm]
    change lift (bs (.inl j)) = _
    rw [hM j]
    funext i t
    simp only [lift,LinearEquiv.funCongrLeft_apply,LinearMap.funLeft_apply,thirdPureRow,
      Pi.smul_apply,smul_eq_mul]
    rw [show (.inl (md j) : Fin ((2+2*n)+1) ⊕ S') = z (.inl (mark j)) from rfl]
    simp only [Pi.single_apply,z.injective.eq_iff]
    simp only [mark,er]
  · intro q
    simp only [Basis.map_apply,Basis.reindex_apply,Equiv.sumCongr_symm,Equiv.symm_symm]
    change lift (bs (.inr (et q))) = _
    rw [(hB (et q)).2]
    funext i t
    have hpq : (.inr (et q).1 : Fin ((2+2*n)+1) ⊕ S') = z (.inr q.1) := rfl
    simp only [lift,LinearEquiv.funCongrLeft_apply,LinearMap.funLeft_apply,thirdPureRow,
      Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    rw [hpq]
    simp only [Pi.single_apply, z.injective.eq_iff]
    have hBase : Sum.elim
        (fun x : Fin (2+2*n) × Fin k => Pi.single (Sum.inl ((md x.2).succAbove x.1)) (1:ℂ))
        (fun _ => (0 : Fin ((2+2*n)+1) ⊕ S' → ℂ)) (re (et q)) (z i) =
        Sum.elim (base q) (fun _ => 0) i := by
      cases i <;> cases hf : re (et q) <;> simp [hf,base,base0,z,Pi.single_apply]
    have hSy : sy q t = (if t = Sum.elim Prod.snd Prod.snd (re (et q)) then 1 else 0) := by
      simp only [sy,y₀,Pi.single_apply]
      by_cases h : t = Sum.elim Prod.snd Prod.snd (re (et q))
      · simp only [if_pos h]
        exact if_pos h
      · simp only [if_neg h]
        exact if_neg h
    rw [hBase,hSy]

#print axioms higher_actual_original_slots1759
end RectangularH3.LowDeficit
