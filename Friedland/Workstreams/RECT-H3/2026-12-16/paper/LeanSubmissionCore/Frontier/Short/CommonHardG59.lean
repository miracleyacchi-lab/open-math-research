import HardLeakG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {ι W : Type*} [DecidableEq ι] [AddCommGroup W] [Module ℂ W]

/-- Removing the reserved donor label and joining the other donor labels
to the recipient list spans the old B axis. Its distinguished vector can
then be moved into the intersection with prescribed donor coefficient 1.
This is the actual common direction used in G59, not abstract generic
intersection dimension. -/
theorem common_reserved (y : ι → W) (s t : Finset ι) (j : ι)
    (htop : Submodule.span ℂ (y '' ((s.erase j : Finset ι) : Set ι)) ⊔
      Submodule.span ℂ (y '' (t : Set ι)) = ⊤)
    (hj : j ∈ s) :
    ∃ w ∈ Submodule.span ℂ (y '' (s : Set ι)),
      w ∈ Submodule.span ℂ (y '' (t : Set ι)) ∧
      w-y j ∈ Submodule.span ℂ (y '' ((s.erase j : Finset ι) : Set ι)) := by
  classical
  let D := Submodule.span ℂ (y '' (s : Set ι))
  let D₀ := Submodule.span ℂ (y '' ((s.erase j : Finset ι) : Set ι))
  let R := Submodule.span ℂ (y '' (t : Set ι))
  have h₀ : D₀ ≤ D := Submodule.span_mono (Set.image_mono (by
    intro k hk
    exact Finset.mem_of_mem_erase hk))
  have hy : y j ∈ D := Submodule.subset_span ⟨j,hj,rfl⟩
  have hQ : y j ∈ D₀ ⊔ R := by
    change y j ∈ Submodule.span ℂ (y '' ((s.erase j : Finset ι) : Set ι)) ⊔
      Submodule.span ℂ (y '' (t : Set ι))
    rw [htop]
    trivial
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hQ
  refine ⟨v,?_,hv,?_⟩
  · have hh := D.sub_mem hy (h₀ hu)
    rwa [← he,add_sub_cancel_left] at hh
  · rw [← he,show v-(u+v) = -u by abel]
    exact D₀.neg_mem hu

/-- In the donor quotient by its unreserved labels, the direction from
common_reserved has exactly the same class as the reserved y_j. -/
theorem reserved_coefficient (y : ι → W) (s t : Finset ι) (j : ι)
    (htop : Submodule.span ℂ (y '' ((s.erase j : Finset ι) : Set ι)) ⊔
      Submodule.span ℂ (y '' (t : Set ι)) = ⊤)
    (hj : j ∈ s) :
    ∃ w ∈ Submodule.span ℂ (y '' (s : Set ι)),
      w ∈ Submodule.span ℂ (y '' (t : Set ι)) ∧
      (Submodule.span ℂ (y '' ((s.erase j : Finset ι) : Set ι))).mkQ w =
        (Submodule.span ℂ (y '' ((s.erase j : Finset ι) : Set ι))).mkQ (y j) := by
  classical
  obtain ⟨w,hw,ht,he⟩ := common_reserved y s t j htop hj
  refine ⟨w,hw,ht,?_⟩
  let D₀ := Submodule.span ℂ (y '' ((s.erase j : Finset ι) : Set ι))
  have hk : w-y j ∈ LinearMap.ker D₀.mkQ := by rwa [Submodule.ker_mkQ]
  exact sub_eq_zero.mp (by rw [← map_sub]; exact LinearMap.mem_ker.mp hk)

/-- Perturbing the single old-B tilt vector at index q changes the true
signed derivative of (1) by exactly c_q/(t_q−t_i) times the perturbation.
Allowed coefficient vectors are over the foreign labels only, expressed
here by c_i=0, so no contribution from perturbing the owner is hidden. -/
theorem derivative_change {a : ℕ} (i q : Fin a) (hq : q ≠ i)
    (c : Fin a → ℂ) (u : Fin a → W) (w : W) (η : ℂ) :
    let upd := Function.update u q (u q + η • w)
    (∑ j, (c j/(slope j-slope i)) • (upd j-upd i)) =
      (∑ j, (c j/(slope j-slope i)) • (u j-u i)) +
        (c q/(slope q-slope i)*η) • w := by
  classical
  dsimp only
  rw [Function.update_of_ne (Ne.symm hq)]
  have hs (j : Fin a) :
      (c j/(slope j-slope i)) • (Function.update u q (u q+η • w) j-u i) =
        (c j/(slope j-slope i)) • (u j-u i) +
          if j=q then (c q/(slope q-slope i)*η) • w else 0 := by
    by_cases hh : j=q
    · subst j
      rw [Function.update_self,if_pos rfl]
      rw [show u q+η • w-u i = (u q-u i)+η • w by abel,smul_add,mul_smul]
    · rw [Function.update_of_ne hh,if_neg hh,add_zero]
  simp_rw [hs]
  rw [Finset.sum_add_distrib]
  simp

#print axioms common_reserved
#print axioms reserved_coefficient
#print axioms derivative_change
end
end RectangularH3.G59
