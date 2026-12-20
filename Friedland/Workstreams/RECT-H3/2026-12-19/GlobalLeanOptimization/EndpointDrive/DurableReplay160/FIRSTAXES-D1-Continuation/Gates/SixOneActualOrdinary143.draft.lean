import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic

namespace RectangularH3.FirstAxes.SixOne
open Module

theorem sixActualOrdinaryOutside143 {I J : Type*} [Fintype I] [Fintype J]
    (W : Submodule ℂ (I × J → ℂ)) (hW : W ≠ ⊤) :
    ∃ (y : I → ℂ) (z : J → ℂ), (fun p : I×J => y p.1 * z p.2) ∉ W := by
  classical
  by_contra! h
  apply hW
  apply top_le_iff.mp
  rw [← (Pi.basisFun ℂ (I×J)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  rw [Pi.basisFun_apply]
  have he : Pi.single (i,j) (1:ℂ) =
      (fun p : I×J => (Pi.single i (1:ℂ) : I→ℂ) p.1 * (Pi.single j (1:ℂ) : J→ℂ) p.2) := by
    funext ⟨u,v⟩
    simp only [Pi.single_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [he]
  exact h _ _

theorem sixActualOrdinaryLiftOutside143 {I J B C : Type*} [Fintype I] [Fintype J]
    (U : Submodule ℂ (B → ℂ)) (P : (B → ℂ) →ₗ[ℂ] (I → ℂ))
    (Q : (C → ℂ) →ₗ[ℂ] (J → ℂ)) (hP : Function.Surjective (P.domRestrict U))
    (hQ : Function.Surjective Q)
    (W : Submodule ℂ (I × J → ℂ)) (hW : W ≠ ⊤) :
    ∃ (y : U) (z : C → ℂ), (fun p : I×J => P y.val p.1 * Q z p.2) ∉ W := by
  obtain ⟨Y,Z,h⟩ := sixActualOrdinaryOutside143 W hW
  obtain ⟨y,hy⟩ := hP Y
  obtain ⟨z,hz⟩ := hQ Z
  change P y.val=Y at hy
  exact ⟨y,z,by rw [hy,hz]; exact h⟩

#print axioms sixActualOrdinaryLiftOutside143
#print axioms sixActualOrdinaryOutside143
end RectangularH3.FirstAxes.SixOne

namespace RectangularH3.FirstAxes.SixOne
open Module

/-- Spend at most the available number of distinct free slots. Every added
rank-one column is lifted through the *same* fixed middle and third maps. -/
theorem sixActualOrdinaryComplete143 {I J B C : Type*} [Fintype I] [Fintype J]
    (U : Submodule ℂ (B → ℂ)) (P : (B → ℂ) →ₗ[ℂ] (I → ℂ))
    (Q : (C → ℂ) →ₗ[ℂ] (J → ℂ))
    (hP : Function.Surjective (P.domRestrict U)) (hQ : Function.Surjective Q)
    (W : Submodule ℂ (I × J → ℂ)) (n : ℕ)
    (budget : finrank ℂ (I × J → ℂ) ≤ finrank ℂ W + n) :
    ∃ xs : List (U × (C → ℂ)), xs.length ≤ n ∧
      W ⊔ Submodule.span ℂ {v | ∃ x ∈ xs, v = (fun p : I×J =>
        P x.1.val p.1 * Q x.2 p.2)} = ⊤ := by
  classical
  induction n generalizing W with
  | zero =>
    have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le W) (by simpa using budget))
    exact ⟨[],by simp [htop]⟩
  | succ n ih =>
    by_cases htop : W = ⊤
    · exact ⟨[],by simp [htop]⟩
    obtain ⟨y,z,hyz⟩ := sixActualOrdinaryLiftOutside143 U P Q hP hQ W htop
    let v : I×J → ℂ := fun p => P y.val p.1 * Q z p.2
    let W' := W ⊔ Submodule.span ℂ {v}
    have hv : v ∈ W' := (show Submodule.span ℂ {v} ≤ W' from le_sup_right) (Submodule.subset_span (by simp))
    have hlt : W < W' := lt_of_le_of_ne le_sup_left (fun h => hyz (h.symm ▸ hv))
    have hdim : finrank ℂ W < finrank ℂ W' := Submodule.finrank_lt_finrank_of_lt hlt
    have hb : finrank ℂ (I×J → ℂ) ≤ finrank ℂ W' + n := by omega
    obtain ⟨xs,hlen,hx⟩ := ih W' hb
    refine ⟨(y,z)::xs, by simpa using Nat.succ_le_succ hlen, ?_⟩
    have he : {v' | ∃ x ∈ (y,z)::xs, v' = (fun p : I×J => P x.1.val p.1 * Q x.2 p.2)} =
        insert v {v' | ∃ x ∈ xs, v' = (fun p : I×J => P x.1.val p.1 * Q x.2 p.2)} := by
      ext v'
      simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff, v]
      constructor
      · rintro ⟨x,hx,hv'⟩
        rcases hx with rfl|hx
        · exact Or.inl hv'
        · exact Or.inr ⟨x,hx,hv'⟩
      · rintro (hv'|⟨x,hx,hv'⟩)
        · exact ⟨(y,z),Or.inl rfl,hv'⟩
        · exact ⟨x,Or.inr hx,hv'⟩
    rw [he, Submodule.span_insert, ← sup_assoc]
    exact hx

#print axioms sixActualOrdinaryComplete143
end RectangularH3.FirstAxes.SixOne
