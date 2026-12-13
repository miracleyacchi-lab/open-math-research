import Compression
namespace ResearchVerification.Friedland.RectH2.CrossOpen
open Module Matrix MvPolynomial
open scoped BigOperators
noncomputable section

def chord {I J : Type} (A B : Matrix I J ℂ) : Matrix I J (MvPolynomial Unit ℂ) :=
  Matrix.of fun i j => (1-X ())*C (A i j)+X ()*C (B i j)
theorem at_zero {I J : Type} (A B : Matrix I J ℂ) :
    (chord A B).map (eval fun _ => (0 : ℂ))=A := by ext; simp [chord]
theorem at_one {I J : Type} (A B : Matrix I J ℂ) :
    (chord A B).map (eval fun _ => (1 : ℂ))=B := by ext; simp [chord]
theorem at_t {I J : Type} (A B : Matrix I J ℂ) (x : Unit → ℂ) :
    (chord A B).map (eval x)=(1-x ()) • A+x () • B := by
  ext
  simp [chord]

theorem share {I J N O : Type} [Fintype I] [Fintype J] [Fintype N] [Fintype O]
    (A B : Matrix I J ℂ) (U V : Matrix N O ℂ) :
    ∃ t : ℂ, A.rank ≤ ((1-t) • A+t • B).rank ∧
      V.rank ≤ ((1-t) • U+t • V).rank := by
  classical
  obtain ⟨P,hP,h₁⟩ := GenericRankOpen.rank_bound_polynomial (chord A B) (fun _ => 0)
  obtain ⟨Q,hQ,h₂⟩ := GenericRankOpen.rank_bound_polynomial (chord U V) (fun _ => 1)
  have he : ∃ x : Unit → ℂ, eval x (P*Q)≠0 := by
    by_contra! h
    apply mul_ne_zero hP hQ
    apply MvPolynomial.funext
    intro x
    rw [h x,map_zero]
  obtain ⟨x,hx⟩ := he
  rw [map_mul] at hx
  obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp hx
  specialize h₁ x hp
  specialize h₂ x hq
  rw [at_zero,at_t] at h₁
  rw [at_one,at_t] at h₂
  exact ⟨x (),h₁,h₂⟩

theorem inject_of_rank {E N : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (u v : E →ₗ[ℂ] (N → ℂ)) (hv : Function.Injective v)
    (h : finrank ℂ (LinearMap.range v) ≤ finrank ℂ (LinearMap.range u)) :
    Function.Injective u := by
  have e := v.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hv,finrank_bot,add_zero] at e
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.finrank_eq_zero.mp (by have := u.finrank_range_add_finrank_ker;omega)

theorem compatible {E I J N : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [Fintype I] [Fintype J] [Fintype N] (A B : Matrix I J ℂ)
    (U V : E →ₗ[ℂ] (N → ℂ)) (hv : Function.Injective V) :
    ∃ t : ℂ, A.rank ≤ ((1-t) • A+t • B).rank ∧
      Function.Injective ((1-t) • U+t • V : E →ₗ[ℂ] (N → ℂ)) := by
  classical
  let b := finBasis ℂ E
  let e := b.equivFun.symm
  let M := fun L : E →ₗ[ℂ] (N → ℂ) => LinearMap.toMatrix' (L.comp e.toLinearMap)
  have he (L) : (M L).rank=finrank ℂ (LinearMap.range L) := by
    change finrank ℂ (LinearMap.range (M L).mulVecLin)=_
    unfold M
    rw [← Matrix.toLin'_apply',Matrix.toLin'_toMatrix']
    have h : LinearMap.range (L.comp e.toLinearMap)=LinearMap.range L :=
      LinearMap.range_comp_of_range_eq_top L (LinearMap.range_eq_top.mpr e.surjective)
    rw [h]
  obtain ⟨t,ht,hr⟩ := share A B (M U) (M V)
  refine ⟨t,ht,inject_of_rank _ _ hv ?_⟩
  rw [← he, ← he]
  have h : M ((1-t) • U+t • V)=(1-t) • M U+t • M V := by
    unfold M
    rw [LinearMap.add_comp,LinearMap.smul_comp,LinearMap.smul_comp,map_add,map_smul,map_smul]
  rw [h]
  exact hr

end
end ResearchVerification.Friedland.RectH2.CrossOpen
