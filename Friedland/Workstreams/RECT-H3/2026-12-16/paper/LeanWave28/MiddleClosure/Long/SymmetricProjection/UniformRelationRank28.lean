import RelationSpark28
import RankOpen

/-! From polynomial equations and permutation symmetry to equality of
    all intrinsic projection ranks. Relabelling need not preserve any
    particular basis of the moving relation space. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {σ I : Type*} [Fintype I] {N ρ : ℕ}

def stack28 (M : Matrix I (Fin N) (MvPolynomial σ ℂ)) (t : Fin ρ ↪ Fin N) :
    Matrix (I ⊕ Fin ρ) (Fin N) (MvPolynomial σ ℂ) :=
  Matrix.of fun i j => Sum.elim (fun k => M k j)
    (fun k => if j = t k then 1 else 0) i

omit [Fintype I] in
theorem stack_ker28 (M : Matrix I (Fin N) (MvPolynomial σ ℂ)) (t : Fin ρ ↪ Fin N)
    (x : σ → ℂ) :
    LinearMap.ker (((stack28 M t).map (eval x)).mulVecLin) =
      LinearMap.ker (M.map (eval x)).mulVecLin ⊓ LinearMap.ker (restrict28 t) := by
  classical
  have aux (u : Fin N → ℂ) (k : Fin ρ) :
      (((stack28 M t).map (eval x)).mulVecLin u) (Sum.inr k) = u (t k) := by
    simp [stack28,Matrix.mulVec,dotProduct]
  ext u
  rw [Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    refine ⟨funext (fun i => congrFun h (Sum.inl i)),?_⟩
    funext k
    exact (aux u k).symm.trans (congrFun h (Sum.inr k))
  · rintro ⟨h,h'⟩
    funext k
    cases k with
    | inl i => exact congrFun h i
    | inr i => exact (aux u i).trans (congrFun h' i)

omit [Fintype I] in
theorem stack_count28 (M : Matrix I (Fin N) (MvPolynomial σ ℂ)) (t : Fin ρ ↪ Fin N)
    (x : σ → ℂ) :
    let U := LinearMap.ker (M.map (eval x)).mulVecLin
    finrank ℂ (U.map (restrict28 t)) + Gale.rankC (M.map (eval x)) =
      Gale.rankC ((stack28 M t).map (eval x)) := by
  let U := LinearMap.ker (M.map (eval x)).mulVecLin
  have h := ((restrict28 t).domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← U.finrank_map_subtype_eq,
    Submodule.map_comap_subtype] at h
  have ha := ((stack28 M t).map (eval x)).mulVecLin.finrank_range_add_finrank_ker
  have hb := (M.map (eval x)).mulVecLin.finrank_range_add_finrank_ker
  rw [stack_ker28] at ha
  dsimp only [Gale.rankC]
  unfold U at h
  omega

/-- The rank can be transported to *some* relabelled point. Neither a
    common maximizing point nor an invariant polynomial matrix is required. -/
theorem generic_uniform28 (M : Matrix I (Fin N) (MvPolynomial σ ℂ))
    (hsymm : ∀ (s t : Fin ρ ↪ Fin N) (x : σ → ℂ),
      ∃ y : σ → ℂ, Gale.rankC ((stack28 M s).map (eval x)) ≤
        Gale.rankC ((stack28 M t).map (eval y))) :
    Contact.Generic (fun x : σ → ℂ =>
      let U := LinearMap.ker (M.map (eval x)).mulVecLin
      ∀ s t : Fin ρ ↪ Fin N, finrank ℂ (U.map (restrict28 s)) =
        finrank ℂ (U.map (restrict28 t))) := by
  classical
  let r := fun t : Fin ρ ↪ Fin N => fun x : σ → ℂ =>
    Gale.rankC ((stack28 M t).map (eval x))
  have hall : Contact.Generic (fun x : σ → ℂ => ∀ t : Fin ρ ↪ Fin N,
      ∀ y : σ → ℂ, r t y ≤ r t x) := by
    apply Contact.generic_forall
    intro t
    have hb : BddAbove (Set.range (r t)) := by
      refine ⟨N,?_⟩
      rintro _ ⟨x,rfl⟩
      simpa only [finrank_pi,Fintype.card_fin] using
        LinearMap.finrank_range_le ((stack28 M t).map (eval x)).mulVecLin
    obtain ⟨z,hz⟩ := Nat.sSup_mem (Set.range_nonempty (r t)) hb
    apply (Gale.generic_rank_ge (stack28 M t) z).mono
    intro x hx y
    exact (le_csSup hb (Set.mem_range_self y)).trans (hz ▸ hx)
  apply hall.mono
  intro x hx _ s t
  have hle (u v : Fin ρ ↪ Fin N) : r u x ≤ r v x := by
    obtain ⟨y,hy⟩ := hsymm u v x
    exact hy.trans (hx v y)
  exact Nat.add_right_cancel ((stack_count28 M s x).trans
    ((le_antisymm (hle s t) (hle t s)).trans (stack_count28 M t x).symm))

#print axioms stack_ker28
#print axioms stack_count28
#print axioms generic_uniform28
end
end RectangularH3.FortyEight
