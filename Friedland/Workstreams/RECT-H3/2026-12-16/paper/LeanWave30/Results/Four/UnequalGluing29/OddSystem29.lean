import OddLift29

/-! A common input indexing for arbitrary lengths on the opposing sides. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym
noncomputable section
open scoped BigOperators
variable {l m n : ℕ} {P : Type*} [Fintype P]
abbrev Rows (l m n : ℕ) := (Fin l × Fin n) ⊕ Fin m ⊕ Fin m ⊕ (Fin m × Fin m)
variable (t : Fin m → ℂ) (T : Fin n → ℂ) (z : Fin m → Fin l → ℂ) (u : ℕ) (y : Fin m → P → ℂ) (Y : Fin n → P → ℂ)
def matrix : Input l m P →ₗ[ℂ] (Rows l m n → ℂ) :=
  LinearMap.pi fun a => a.elim
    (fun r => coord (Y r.2) (.inl r.1) + T r.2 • coord (Y r.2) (.inr (.inl r.1)))
    (fun b => b.elim (fun i => row0 (z i) (y i)) (fun c =>
      c.elim (fun i => row1 (z i) (y i))
        (fun e => diff u (t e.2) (t e.1) • row0 (z e.1) (y e.2) - coord (y e.2) (.inr (.inr e.1)))))

theorem equations (v : Input l m P) :
    matrix t T z u y Y v=0 ↔
    (∀ r i, read (Y i) (part0 v r)+T i*read (Y i) (part1 v r)=0) ∧
    (∀ i, sample (z i) (y i) (part0 v)=0) ∧
    (∀ i, sample (z i) (y i) (part1 v)=0) ∧
    (∀ i j, diff u (t j) (t i) * sample (z i) (y j) (part0 v) = read (y j) (part2 v i)) := by
  constructor
  · intro h
    refine ⟨fun r i => ?_,fun i => ?_,fun i => ?_,fun i j => ?_⟩
    · simpa [matrix,coord_eval] using congrFun h (.inl (r,i))
    · simpa [matrix,row0_eval] using congrFun h (.inr (.inl i))
    · simpa [matrix,row1_eval] using congrFun h (.inr (.inr (.inl i)))
    · simpa [matrix,coord_eval,row0_eval,sub_eq_zero] using congrFun h (.inr (.inr (.inr (i,j))))
  · rintro ⟨hr,hf,hg,ha⟩
    funext a
    rcases a with ⟨r,i⟩|i|i|⟨i,j⟩
    · simpa [matrix,coord_eval] using hr r i
    · simpa [matrix,row0_eval] using hf i
    · simpa [matrix,row1_eval] using hg i
    · simpa [matrix,coord_eval,row0_eval,sub_eq_zero] using ha i j

theorem dual_iff : Dual t T z u y Y ↔ ∀ v, matrix t T z u y Y v=0 → v=0 := by
  constructor
  · intro h v hv
    obtain ⟨hr,hf,hg,ha⟩ := (equations _ _ _ _ _ _ _).mp hv
    obtain ⟨h₀,h₁,h₂⟩ := h _ _ _ hr hf hg ha
    funext a
    rcases a with ⟨r|r|i,p⟩
    · exact congrFun (congrFun h₀ r) p
    · exact congrFun (congrFun h₁ r) p
    · exact congrFun (congrFun h₂ i) p
  · intro h f g A hr hf hg ha
    have hv := h (join f g A) ((equations _ _ _ _ _ _ _).mpr ⟨hr,hf,hg,ha⟩)
    exact ⟨funext fun r => funext fun p => congrFun hv (.inl r,p),
      funext fun r => funext fun p => congrFun hv (.inr (.inl r),p),
      funext fun i => funext fun p => congrFun hv (.inr (.inr i),p)⟩


#print axioms dual_iff
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym
