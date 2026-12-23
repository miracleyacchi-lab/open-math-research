import EvenDivisorTwoRow1405
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators Matrix

noncomputable def usualTwoConditions1405 {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {k : ℕ} (D : Submodule ℂ (V →ₗ[ℂ] (Fin k→ℂ)))
    (P Q : W →ₗ[ℂ] (Fin k→ℂ)) (x : V) (y : W) :
    D →ₗ[ℂ] (Fin 2→ℂ) where
  toFun F a := if a=0 then dotProduct (F.val x) (P y)
    else dotProduct (F.val x) (Q y)
  map_add' F G := by
    ext a
    fin_cases a <;> simp [Submodule.coe_add,LinearMap.add_apply,add_dotProduct]
  map_smul' c F := by
    ext a
    fin_cases a <;> simp [LinearMap.smul_apply,smul_dotProduct]

/-- The first alternative in 6.160 on the actual current solution
space D: if a two-value minor exists at one input, one choice of
the second factor lowers the dimension by exactly two. -/
theorem ordinary_two_drop1405 {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {k : ℕ} (D : Submodule ℂ (V →ₗ[ℂ] (Fin k→ℂ)))
    (P Q : W →ₗ[ℂ] (Fin k→ℂ))
    (hP : Function.Surjective P)
    (hp : ∀ c : ℂ,Function.Surjective (Q-c • P))
    (F G : D) (x : V) (i j : Fin k)
    (h : F.val x i*G.val x j-F.val x j*G.val x i≠0) :
    ∃ y : W, Function.Surjective (usualTwoConditions1405 D P Q x y) ∧
      Module.finrank ℂ (LinearMap.ker (usualTwoConditions1405 D P Q x y)) + 2 =
        Module.finrank ℂ D := by
  classical
  obtain ⟨y,hy⟩ := ordinary_pair_minor1405 P Q hP hp (F.val x) (G.val x) i j h
  let u : Fin 2→ℂ := ![dotProduct (F.val x) (P y),dotProduct (G.val x) (P y)]
  let v : Fin 2→ℂ := ![dotProduct (F.val x) (Q y),dotProduct (G.val x) (Q y)]
  have hd : u 0*v 1-u 1*v 0≠0 := by simpa [u,v] using hy
  have hs := two_value_rows_surj1405 u v 0 1 hd
  have hsurj : Function.Surjective (usualTwoConditions1405 D P Q x y) := by
    intro z
    obtain ⟨c,hc⟩:=hs z
    refine ⟨c 0 • F+c 1 • G,?_⟩
    rw [map_add,map_smul,map_smul]
    funext a
    fin_cases a
    · have hh:=congrFun hc 0
      change ((fun a b=>if (a:Fin 2)=0 then u b else v b : Matrix (Fin 2) (Fin 2) ℂ)*ᵥc) 0=z 0 at hh
      change c 0*dotProduct (F.val x) (P y)+c 1*dotProduct (G.val x) (P y)=z 0
      simpa only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,if_pos rfl,if_true,u,Matrix.cons_val_zero,
        Matrix.cons_val_one,mul_comm] using hh
    · have hh:=congrFun hc 1
      change ((fun a b=>if (a:Fin 2)=0 then u b else v b : Matrix (Fin 2) (Fin 2) ℂ)*ᵥc) 1=z 1 at hh
      change c 0*dotProduct (F.val x) (Q y)+c 1*dotProduct (G.val x) (Q y)=z 1
      simpa only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,show (1:Fin 2)≠0 by decide,if_false,v,
        Matrix.cons_val_zero,Matrix.cons_val_one,mul_comm] using hh
  refine ⟨y,hsurj,?_⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker (K:=ℂ) (V:=↥D) (usualTwoConditions1405 D P Q x y)
  rw [LinearMap.range_eq_top_of_surjective _ hsurj,finrank_top] at hdim
  have he : Module.finrank ℂ (Fin 2→ℂ)=2 := by simp
  rw [he] at hdim
  omega

#print axioms usualTwoConditions1405
#print axioms ordinary_two_drop1405
end RectangularH3.EvenDivisor
