import G29Singleton74Surjective
namespace RectangularH3.External.G29
open RectangularH3.Packet
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private def legalKeys : (Fin 608 ⊕ Fin 25) → (Fin 608 ⊕ Fin 47) → Prop
  | .inl i,.inr _ => owner i = 74
  | .inr _,.inl j => owner j = 74
  | .inr _,.inr _ => False
  | .inl i,.inl j => i=j ∨
      (owner i=owner j ∧ exp01 i<exp01 j ∧ (i=363 ∨ i=594)) ∨
      (owner j=owner i ∧ exp01 j<exp01 i ∧ (j=363 ∨ j=594))

private instance legalKeysDec (i : Fin 608 ⊕ Fin 25) (j : Fin 608 ⊕ Fin 47) :
    Decidable (legalKeys i j) := by
  cases i <;> cases j <;> unfold legalKeys <;> infer_instance

private theorem legalKeys_rows74 : ∀ i, legalKeys (keyX i) (keyY i) := by
  decide +kernel

theorem rows74_allowed {P : ListOf 608 75}
    (h363 : P 363=axis 74) (h594 : P 594=axis 74)
    (i : Fin 1175) : WideBlockAllowed owner P exp01 (rows74 i) := by
  have hP (j : Fin 608) (h : j=363 ∨ j=594) : P j=axis 74 :=
    h.elim (fun h => h.symm ▸ h363) (fun h => h.symm ▸ h594)
  have h := legalKeys_rows74 i
  unfold rows74
  cases hx : keyX i with
  | inr u =>
    cases hy : keyY i with
    | inr v => simp [hx,hy,legalKeys] at h
    | inl j =>
      have hj : owner j=74 := by simpa [hx,hy,legalKeys] using h
      rw [← hj]
      exact .first j u
  | inl j =>
    cases hy : keyY i with
    | inr v =>
      have hj : owner j=74 := by simpa [hx,hy,legalKeys] using h
      rw [← hj]
      exact .second j v
    | inl k =>
      have hh : legalKeys (.inl j) (.inl k) := by simpa only [hx,hy] using h
      rcases hh with h | ⟨ho,he,hstar⟩ | ⟨ho,he,hstar⟩
      · subst k
        exact .radial 74 j
      · rw [← hP j hstar]
        exact .cross j k ho he
      · rw [← hP k hstar]
        exact .transpose k j ho he

def localRoster74 (i : Fin 608) : Coords 75 :=
  if i=363 ∨ i=594 then axis 74 else localP01 i

theorem rows74_allowed_local (i : Fin 1175) :
    WideBlockAllowed owner localRoster74 exp01 (rows74 i) :=
  rows74_allowed (by simp [localRoster74]) (by simp [localRoster74]) i

theorem rows74_support (i : Fin 1175) (k : Fin 75) (h : classify k ≠ 37) :
    (rows74 i).2 k = 0 := by
  have hk : (74 : Fin 75) ≠ k := fun h' => h (h' ▸ rfl)
  simp [rows74,axis,hk]

#print axioms rows74_allowed
#print axioms rows74_support
end
end RectangularH3.External.G29
