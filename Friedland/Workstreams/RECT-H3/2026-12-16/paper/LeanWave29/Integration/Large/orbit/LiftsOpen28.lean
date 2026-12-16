import LiftEquations28
import SelectedRadials28

/-! A single genuine witness for independence modulo the selected
    radials persists on a principal open, even for moving sections. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b r p N : ℕ} {σ D : Type*} [Fintype D]

theorem lifted_open28
    (Y : Fin p → Fin b → Fin a → MvPolynomial σ ℂ)
    (Q : D → Fin b → Fin a → MvPolynomial σ ℂ)
    (z : σ → ℂ) (hQ : LinearIndependent ℂ (fun d => sectionValue28 z (Q d)))
    (hi : LinearIndependent ℂ (fun l =>
      (Submodule.span ℂ (Set.range (fun d => sectionValue28 z (Q d)))).mkQ
        (sectionValue28 z (Y l)))) :
    Contact.Generic (fun x : σ → ℂ =>
      LinearIndependent ℂ (fun l =>
        (Submodule.span ℂ (Set.range (fun d => sectionValue28 x (Q d)))).mkQ
          (sectionValue28 x (Y l)))) := by
  let R := fun x => Submodule.span ℂ (Set.range (fun d => sectionValue28 x (Q d)))
  let M := augmented28 Y (fun _ : Fin 0 => 0) Q
  let A := fun x => (M.map (eval x)).mulVecLin
  have he (x : σ → ℂ) (v : Fin p ⊕ Fin 0 ⊕ D → ℂ) :
      v ∈ LinearMap.ker (A x) ↔
        (∑ l, v (Sum.inl l) • sectionValue28 x (Y l)) =
        ∑ d, v (Sum.inr (Sum.inr d)) • sectionValue28 x (Q d) := by
    simpa only [Finset.univ_eq_empty,Finset.sum_empty,sub_zero] using
      augmented_kernel28 Y (fun _ : Fin 0 => 0) Q x v
  have hz : LinearMap.ker (A z) = ⊥ := by
    rw [Fintype.linearIndependent_iff] at hi hQ
    apply bot_unique
    intro v hv
    have hv' := (he z v).mp hv
    have hy (l) : v (Sum.inl l) = 0 := by
      apply hi (fun i => v (Sum.inl i)) _ l
      have hmem : (∑ k, v (Sum.inl k) • sectionValue28 z (Y k)) ∈ R z := by
        rw [hv']
        apply Submodule.sum_mem
        intro d _
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self d))
      have hm := (Submodule.Quotient.mk_eq_zero (R z)).mpr hmem
      change (R z).mkQ (∑ k, v (Sum.inl k) • sectionValue28 z (Y k)) = 0 at hm
      simp only [map_sum,map_smul] at hm
      exact hm
    have hq (d) : v (Sum.inr (Sum.inr d)) = 0 := by
      apply hQ (fun k => v (Sum.inr (Sum.inr k))) _ d
      rw [← hv']
      simp [hy]
    change v = 0
    funext i
    rcases i with l|i|d
    · exact hy l
    · exact Fin.elim0 i
    · exact hq d
  apply (Gale.generic_rank_ge M z).mono
  intro x hx
  have hA := (A z).finrank_range_add_finrank_ker
  rw [hz,finrank_bot,add_zero] at hA
  have hB := (A x).finrank_range_add_finrank_ker
  change finrank ℂ (LinearMap.range (A z)) ≤ finrank ℂ (LinearMap.range (A x)) at hx
  have hk : LinearMap.ker (A x) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  rw [Fintype.linearIndependent_iff]
  intro u hu i
  have hmem : (∑ l, u l • sectionValue28 x (Y l)) ∈ R x := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (R x).mkQ (∑ l, u l • sectionValue28 x (Y l)) = 0
    simp only [map_sum,map_smul]
    exact hu
  unfold R at hmem
  rw [← Fintype.range_linearCombination] at hmem
  obtain ⟨q,hq⟩ := hmem
  let v := Sum.elim u (Sum.elim (fun _ : Fin 0 => 0) q)
  have hv : v ∈ LinearMap.ker (A x) := (he x v).mpr hq.symm
  rw [hk] at hv
  exact congrFun (show v = 0 from hv) (Sum.inl i)

theorem selected_open28
    (out : Fin N ↪ Fin r) (Y : Fin p → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (z : Marks25 r a b → ℂ) (hr : LinearIndependent ℂ (Radial25 z))
    (hi : LinearIndependent ℂ (fun l => (selectedRadials28 out z).mkQ (sectionValue28 z (Y l)))) :
    Contact.Generic (fun x : Marks25 r a b → ℂ =>
      LinearIndependent ℂ (fun l => (selectedRadials28 out x).mkQ (sectionValue28 x (Y l)))) := by
  classical
  let U := (Set.range out)ᶜ
  let Q := fun d : U => radialSection28 a b d.val
  have hQ : LinearIndependent ℂ (fun d => sectionValue28 z (Q d)) := by
    unfold Q
    simp_rw [radial_value28]
    exact hr.comp Subtype.val Subtype.val_injective
  have hs (x : Marks25 r a b → ℂ) :
      Submodule.span ℂ (Set.range (fun d => sectionValue28 x (Q d))) = selectedRadials28 out x := by
    unfold Q
    simp_rw [radial_value28]
    change Submodule.span ℂ (Set.range (Radial25 x ∘ ((↑) : U → Fin r))) = _
    rw [Set.range_comp,Subtype.range_coe]
    rfl
  have h := lifted_open28 Y Q z hQ (by rw [hs]; exact hi)
  apply h.mono
  intro x hx
  rw [hs x] at hx
  exact hx

#print axioms lifted_open28
#print axioms selected_open28
end
end RectangularH3.FortyEight
