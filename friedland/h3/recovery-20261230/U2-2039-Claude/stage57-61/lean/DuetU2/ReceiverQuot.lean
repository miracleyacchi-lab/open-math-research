import DuetU2.GenericReceiver

/-!
# 受け手の条件を商 `V_g = C^K ⊗ C^ℓ` で述べる

`receiver_generic` の受け手の条件（`recvSet` が `C^b ⊗ C^c` を張る）は、商写像 `P : C^b → C^K`、
`Q : C^c → C^ℓ`（`ker P ⊆ span {y_t : blk t = g}`、`ker Q ⊆ span {z_t : blk t = g または nxt (blk t) = g}`、
`Q` は全射）による像

  `{P y_α ⊗ Q z_α}（通常列） ∪ {P jvec ⊗ Q z_u}（送られる列）`

が `C^K ⊗ C^ℓ` を張ることから従う（`recv_of_quot`）。論文の「残る空間は ⊕ V_g、V_g = C^{K_g} ⊗ C^{ℓ_g}」の
一成分版である。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule

set_option linter.unusedSectionVars false

/-- 一成分の核の分解：`P ⊗ Q` の核は `ker P ⊗ C + B ⊗ ker Q` に入る。 -/
theorem ker_PQ_le {k l b c : ℕ} (P : Matrix (Fin k) (Fin b) ℂ) (Q : Matrix (Fin l) (Fin c) ℂ)
    (hQ : Function.Surjective Q.mulVec) (S : Submodule ℂ (Fin b → Fin c → ℂ))
    (hP0 : ∀ y γ, P.mulVec y = 0 → tens y γ ∈ S) (hQ0 : ∀ β z, Q.mulVec z = 0 → tens β z ∈ S) :
    LinearMap.ker (PQ P Q) ≤ S := by
  intro M hM
  rw [LinearMap.mem_ker] at hM
  choose Rv hRv using fun l' : Fin l => hQ (eu l')
  have hQR : ∀ (l' l'' : Fin l), ∑ m, Q l' m * Rv l'' m = if l' = l'' then 1 else 0 := by
    intro l' l''
    have := congrFun (hRv l'') l'
    simpa [Matrix.mulVec, dotProduct, eu] using this
  let VQ : Fin b → Fin l → ℂ := fun j l' => ∑ m, M j m * Q l' m
  let row : Fin b → Fin c → ℂ := fun j m => M j m - ∑ l', VQ j l' * Rv l' m
  have hrow : ∀ j, Q.mulVec (row j) = 0 := by
    intro j; funext l'
    simp only [Matrix.mulVec, dotProduct, row, mul_sub, sum_sub_distrib, mul_sum, Pi.zero_apply]
    rw [sum_comm (s := univ) (t := univ)]
    have : ∑ l'', ∑ m, Q l' m * (VQ j l'' * Rv l'' m) = VQ j l' := by
      simp_rw [show ∀ l'' m, Q l' m * (VQ j l'' * Rv l'' m) = VQ j l'' * (Q l' m * Rv l'' m)
        from fun _ _ => by ring, ← mul_sum, hQR]
      simp
    rw [this]; simp only [VQ]; rw [sub_eq_zero]
    exact sum_congr rfl (fun _ _ => by ring)
  have hcol : ∀ l', P.mulVec (fun j => VQ j l') = 0 := by
    intro l'; funext k'
    have := congrFun (congrFun hM k') l'
    simp only [PQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, VQ, mul_sum, Pi.zero_apply]
    rw [← this]; exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  have hdec : M = (∑ j, tens (eu j) (row j)) + ∑ l', tens (fun j => VQ j l') (Rv l') := by
    funext j m
    simp only [Finset.sum_apply, Pi.add_apply, tens, eu, row]
    rw [sum_eq_single j (fun j' _ hj => by simp [Ne.symm hj]) (by simp)]
    simp only [if_true, one_mul]
    ring
  rw [hdec]
  exact add_mem (sum_mem (fun j _ => hQ0 _ _ (hrow j))) (sum_mem (fun l' _ => hP0 _ _ (hcol l')))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/-- **受け手の条件を商で述べる。** -/
theorem recv_of_quot {k l : ℕ} (blk : ι → Fin a) (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ)
    (dst : ι → Fin a) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ) (Wsp : ι → Submodule ℂ (ι → ℂ))
    {κ3 : Type*} (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a)
    (P : Matrix (Fin k) (Fin b) ℂ) (Q : Matrix (Fin l) (Fin c) ℂ) (hQ : Function.Surjective Q.mulVec)
    (hPk : ∀ y', P.mulVec y' = 0 → y' ∈ span ℂ (y '' {t | blk t = g}))
    (hQk : ∀ z', Q.mulVec z' = 0 → z' ∈ span ℂ (z '' {t | blk t = g ∨ nxt (blk t) = g}))
    (hspan : span ℂ ({x | ∃ k', g3 k' = g ∧ x = tens (P.mulVec (y (t3i k'))) (Q.mulVec (z (t3i k')))} ∪
      {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (P.mulVec (jvec lc uo vsc y u w)) (Q.mulVec (z u))}) = ⊤) :
    span ℂ (recvSet blk nxt lc uo vsc dst y z Wsp t3i g3 g) = ⊤ := by
  classical
  set S := span ℂ (recvSet blk nxt lc uo vsc dst y z Wsp t3i g3 g)
  have hP0 : ∀ y' γ, P.mulVec y' = 0 → tens y' γ ∈ S := by
    intro y' γ h
    have hle : span ℂ (y '' {t | blk t = g}) ≤ S.comap (tensL1 γ) := by
      rw [span_le]; rintro _ ⟨t, ht, rfl⟩
      exact subset_span (Or.inl (Or.inl (Or.inl ⟨t, ht, γ, rfl⟩)))
    exact hle (hPk y' h)
  have hQ0 : ∀ β z', Q.mulVec z' = 0 → tens β z' ∈ S := by
    intro β z' h
    have hle : span ℂ (z '' {t | blk t = g ∨ nxt (blk t) = g}) ≤ S.comap (tensL2 β) := by
      rw [span_le]; rintro _ ⟨t, ht, rfl⟩
      exact subset_span (Or.inl (Or.inl (Or.inr ⟨t, ht, β, rfl⟩)))
    exact hle (hQk z' h)
  have hker := ker_PQ_le P Q hQ S hP0 hQ0
  set R := {x | ∃ k', g3 k' = g ∧ x = tens (y (t3i k')) (z (t3i k'))} ∪
    {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (jvec lc uo vsc y u w) (z u)}
  have himg : PQ P Q '' R = {x | ∃ k', g3 k' = g ∧ x = tens (P.mulVec (y (t3i k'))) (Q.mulVec (z (t3i k')))} ∪
      {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (P.mulVec (jvec lc uo vsc y u w)) (Q.mulVec (z u))} := by
    ext x; constructor
    · rintro ⟨_, (⟨k', hk, rfl⟩ | ⟨u, hu, w, hw, rfl⟩), rfl⟩
      · exact Or.inl ⟨k', hk, PQ_tens _ _ _ _⟩
      · exact Or.inr ⟨u, hu, w, hw, PQ_tens _ _ _ _⟩
    · rintro (⟨k', hk, rfl⟩ | ⟨u, hu, w, hw, rfl⟩)
      · exact ⟨_, Or.inl ⟨k', hk, rfl⟩, PQ_tens _ _ _ _⟩
      · exact ⟨_, Or.inr ⟨u, hu, w, hw, rfl⟩, PQ_tens _ _ _ _⟩
  have htop := span_top_of_quot (PQ P Q) S R hker (by rw [himg]; exact hspan)
  rw [eq_top_iff, ← htop]
  refine sup_le le_rfl (span_le.mpr ?_)
  rintro _ (⟨k', hk, rfl⟩ | ⟨u, hu, w, hw, rfl⟩)
  · exact subset_span (Or.inl (Or.inr ⟨k', hk, rfl⟩))
  · exact subset_span (Or.inr ⟨u, hu, w, hw, rfl⟩)

end RectangularH3.DuetU2
