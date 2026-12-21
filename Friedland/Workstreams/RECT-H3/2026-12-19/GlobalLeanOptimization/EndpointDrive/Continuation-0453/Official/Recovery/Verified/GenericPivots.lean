import NormalSets

/-! Exact generic dimensions for the finitely many possible pivot
receivers, using only ranks of the literal equation matrices. -/
namespace RectangularH3.Gale
open Nodal
noncomputable section

variable {A B R S : Type*} [Fintype A] [Fintype B] [Fintype R] [Fintype S]
variable [DecidableEq A] [DecidableEq B] [DecidableEq S] [DecidableEq R]

omit [Fintype S] [DecidableEq S] in
theorem all_normals_le (z : Vars A B R → ℂ) (p : R) :
    Contact.Generic (fun w : Vars A B R → ℂ => ∀ q : R,
      Module.finrank ℂ (normal w q) ≤ Module.finrank ℂ (normal z p)) := by
  apply Contact.generic_forall
  intro q
  let e := Equiv.swap q p
  have he : e q = p := Equiv.swap_apply_left q p
  apply (generic_normal_dim_le (reparam e z) q).mono
  intro w hw
  rwa [normal_reparam,he] at hw

omit [DecidableEq R] in
theorem all_oneKer_le (z : Vars A B R → ℂ) (s : S → R) (p : R)
    (h : Function.Injective (oneTag s p)) :
    Contact.Generic (fun q : Vars A B R → ℂ => ∀ e : (S ⊕ Unit) ↪ R,
      Module.finrank ℂ (oneKer q (fun t => e (.inl t)) (e (.inr ()))) ≤
        Module.finrank ℂ (oneKer z s p)) := by
  classical
  apply Contact.generic_forall
  intro e
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair e (oneTag s p) e.injective h
  let s' : S → R := fun t => e (.inl t)
  let p' := e (.inr ())
  have he (t : S ⊕ Unit) : π (oneTag s' p' t) = oneTag s p t := by
    rcases t with t|⟨⟩
    · exact hπ (.inl t)
    · exact hπ (.inr ())
  apply (oneKer_open_le (reparam π z) s' p').mono
  intro w hw
  rw [oneKer_reparam z s p π s' p' he] at hw
  exact hw

theorem generic_prepared (a : A) (b : B)
    (s : Fin 2 → S → R) (p : R)
    (hm : 2 ≤ Fintype.card S)
    (hShape : Fintype.card A * Fintype.card B = Fintype.card R+2*Fintype.card S+1)
    (hLower : Fintype.card R+(Fintype.card A-1)+(Fintype.card B-1)+2 ≤
      Fintype.card A * Fintype.card B)
    (hD : ∀ e : S ↪ R, ∃ X : R → A → ℂ, ∃ Y : R → B → ℂ, Direct e X Y)
    (hG : ∃ X : R → A → ℂ, ∃ Y : R → B → ℂ,
      GaleDirect (doubleTag s p) doubleWeight X Y) :
    ∃ z : Vars A B R → ℂ,
      GaleDirect (doubleTag s p) doubleWeight (Xat z) (Yat z) ∧
      Module.finrank ℂ (radSpace z) = 2*Fintype.card S+1 ∧
      (∀ q : R, Module.finrank ℂ (normal z q) = 2) ∧
      (∀ e : S ↪ R, Direct e (Xat z) (Yat z)) ∧
      (∀ e : (S ⊕ Unit) ↪ R, Module.finrank ℂ (oneKer z (fun t => e (.inl t))
        (e (.inr ()))) ≤ 1) := by
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have hOpen := generic_gale (doubleTag s p) doubleWeight hG
  have hR : Fintype.card R ≤ Fintype.card A * Fintype.card B := by rw [hShape]; omega
  have hRad : Contact.Generic (fun z : Vars A B R → ℂ =>
      Module.finrank ℂ (radSpace z) = 2*Fintype.card S+1) := by
    apply (generic_radial hR).mono
    intro q hq
    rw [radSpace_dim q hq,hShape]
    omega
  have hBoth := hOpen.and hRad
  obtain ⟨z₀,hG₀,hW₀⟩ := hBoth.nonempty
  obtain ⟨t,hK⟩ := small_mark_exists z₀ (s 0) (double_direct hG₀ 0) hm hW₀.le
  have hUpper : Contact.Generic (fun z : Vars A B R → ℂ =>
      ∀ q : R, Module.finrank ℂ (normal z q) ≤ 2) :=
    (all_normals_le z₀ (s 0 t)).mono (fun z h q => (h q).trans hK)
  have hNorm : Contact.Generic (fun z : Vars A B R → ℂ =>
      ∀ q : R, Module.finrank ℂ (normal z q) = 2) := by
    apply (hUpper.and (generic_anchor a b)).mono
    rintro z ⟨hu,ha⟩ q
    exact le_antisymm (hu q) (normal_dim_ge z q a b (ha q).1 (ha q).2 hLower)
  have hTriple := hBoth.and hNorm
  obtain ⟨z₁,⟨hG₁,hW₁⟩,hN₁⟩ := hTriple.nonempty
  have hL := (overlap_lines s p hG₁ hW₁.le hN₁).1 0
  have hI := oneTag_inj_of_line (s 0) p (double_direct hG₁ 0) hN₁ hL
  have hDim : Module.finrank ℂ (oneKer z₁ (s 0) p) = 1 :=
    (oneKer_dim z₁ (s 0) p (double_direct hG₁ 0)).trans hL
  have hOne : Contact.Generic (fun z : Vars A B R → ℂ =>
      ∀ e : (S ⊕ Unit) ↪ R, Module.finrank ℂ (oneKer z (fun t => e (.inl t))
        (e (.inr ()))) ≤ 1) :=
    (all_oneKer_le z₁ (s 0) p hI).mono (fun _ he e => by simpa only [hDim] using he e)
  have hDir : Contact.Generic (fun z : Vars A B R → ℂ =>
      ∀ e : S ↪ R, Direct e (Xat z) (Yat z)) :=
    Contact.generic_forall (fun e => Nodal.generic_direct e (hD e))
  obtain ⟨z,⟨⟨hGz,hWz⟩,hNz⟩,hDz,hOz⟩ := (hTriple.and (hDir.and hOne)).nonempty
  exact ⟨z,hGz,hWz,hNz,hDz,hOz⟩

#print axioms generic_prepared
end
end RectangularH3.Gale
