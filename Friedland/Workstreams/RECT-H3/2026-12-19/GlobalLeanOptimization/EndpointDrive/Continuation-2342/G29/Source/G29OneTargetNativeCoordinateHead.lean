import G29OneTargetStart
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis

namespace RectangularH3.G29OneTarget

/-- Projection on actual ambient standard-coordinate tails. This provides
the exact removed span, not merely a count of its proposed generators. -/
theorem native_tail_is_exact_quotient {n : Nat} {J U : Type*} [Fintype J] [Fintype U]
    (h : J ↪ Fin n) (t : U ↪ Fin n) (ht : ∀ u j, t u ≠ h j)
    (hd : Fintype.card J + Fintype.card U = n)
    (p : (Fin n → ℂ) →ₗ[ℂ] (U → ℂ)) (hp : ∀ x u, p x u = x (t u)) :
    Function.Surjective p ∧ p.ker = Submodule.span ℂ
      (Set.range (fun j => (Pi.single (h j) 1 : Fin n → ℂ))) := by
  classical
  have hs : Function.Surjective p := by
    intro x
    refine ⟨fun z => if w : ∃ u, t u = z then x (Classical.choose w) else 0, ?_⟩
    funext u
    rw [hp]
    have w : ∃ v, t v = t u := ⟨u,rfl⟩
    simp only [dif_pos w]
    exact congrArg x (t.injective (Classical.choose_spec w))
  refine ⟨hs, ?_⟩
  let f := fun j => (Pi.single (h j) 1 : Fin n → ℂ)
  have hL : Submodule.span ℂ (Set.range f) ≤ p.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext u
    rw [hp]
    simp [f,ht]
  have hI : LinearIndependent ℂ f := by
    simpa only [f, Function.comp_def, Pi.basisFun_apply] using (Pi.basisFun ℂ (Fin n)).linearIndependent.comp h h.injective
  have hdim := p.finrank_range_add_finrank_ker
  have hpi : Module.finrank ℂ (U → ℂ) = Fintype.card U := by
    let eu := LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivFin U).symm
    rw [eu.finrank_eq, Module.finrank_fin_fun]
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, hpi,
    Module.finrank_fin_fun] at hdim
  have hw : Module.finrank ℂ (Submodule.span ℂ (Set.range f)) = Fintype.card J :=
    finrank_span_eq_card hI
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le hL
  omega

theorem native_start_y_quotient (g : Fin 25) :
    Function.Surjective (nativeStartProjection g) ∧
      (nativeStartProjection g).ker = Submodule.span ℂ (Set.range (start_g g)) := by
  have hM : M g.val≤47 := by
    rcases (cyclic_dimensions g).1 with h|h <;> omega
  let e : Fin (M g.val) ↪ Fin 47 := ⟨Fin.castLE hM, fun _ _ h => Fin.ext
    (congrArg (fun z : Fin 47 => z.val) h)⟩
  let u : Fin (K g.val) ↪ Fin 47 := ⟨tailCoord g, fun _ _ h => Fin.ext
    (Nat.add_left_cancel (congrArg (fun z : Fin 47 => z.val) h))⟩
  have hn (i j) : u i ≠ e j := by
    intro h
    have h' := congrArg (fun z : Fin 47 => z.val) h
    change M g.val+i.val = j.val at h'
    have hj := j.isLt
    omega
  have hd : Fintype.card (Fin (M g.val)) + Fintype.card (Fin (K g.val)) = 47 := by
    have h1 : Fintype.card (Fin (M g.val)) = M g.val := Fintype.card_fin _
    have h2 : Fintype.card (Fin (K g.val)) = K g.val := Fintype.card_fin _
    rw [h1,h2]
    unfold K
    omega
  exact native_tail_is_exact_quotient e u hn hd (nativeStartProjection g) (by intros; rfl)

#print axioms native_tail_is_exact_quotient
#print axioms native_start_y_quotient
end RectangularH3.G29OneTarget
