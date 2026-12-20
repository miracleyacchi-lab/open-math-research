import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis
namespace RectangularH3.SharedSpine
open Module LinearMap
theorem fullMultibatch_leading_three_rows
    {K Y E D A : Type} [Field K] [Infinite K]
    [AddCommGroup Y] [Module K Y] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup D] [Module K D] [AddCommGroup A] [Module K A]
    (restrict : Y →ₗ[K] E) (B : Y →ₗ[K] E) (P₁ : Y →ₗ[K] D) (P_g : Y →ₗ[K] A)
    (F : Set K) (hF : F.Finite)
    (h : Function.Surjective (restrict.prod (P₁.prod P_g))) :
    ∃ lam : K, lam ∉ F ∧ Function.Surjective ((lam • restrict + B).prod (P₁.prod P_g)) := by
  classical
  let M := restrict.prod (P₁.prod P_g)
  obtain ⟨s,hs⟩ := M.exists_rightInverse_of_surjective (range_eq_top.mpr h)
  let C : E →ₗ[K] E := B.comp (s.comp (inl K E (D × A)))
  let c := Module.finBasis K E
  let A₀ : Matrix (Fin (finrank K E)) (Fin (finrank K E)) K := LinearMap.toMatrix c c (-C)
  have hn : A₀.charpoly ≠ 0 := (Matrix.charpoly_monic A₀).ne_zero
  have hf : {x : K | A₀.charpoly.IsRoot x}.Finite := Polynomial.finite_setOfPred_isRoot hn
  obtain ⟨lam,hlam⟩ := (hF.union hf).exists_notMem
  refine ⟨lam, fun hi => hlam (Or.inl hi), ?_⟩
  let N : E →ₗ[K] E := lam • LinearMap.id + C
  have hdet : N.det ≠ 0 := by
    change (lam • (LinearMap.id : E →ₗ[K] E) + C).det ≠ 0
    have hp : A₀.charpoly.eval lam ≠ 0 := fun h0 => hlam (Or.inr h0)
    rw [Matrix.eval_charpoly] at hp
    rw [← LinearMap.det_toMatrix c]
    convert hp using 1
    simp [A₀, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal, sub_neg_eq_add]
  have hInj : Function.Injective N := by
    rw [← ker_eq_bot]
    by_contra hc
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hc)
  have hC : Function.Surjective N :=
    (LinearMap.injective_iff_surjective (f := N)).mp hInj
  rintro ⟨e,d,a⟩
  let y₀ := s (0,d,a)
  obtain ⟨z,hz⟩ := hC (e - B y₀)
  refine ⟨y₀ + s (z,0,0), ?_⟩
  have hy₀ : M y₀ = (0,d,a) := LinearMap.congr_fun hs (0,d,a)
  have hz₀ : M (s (z,0,0)) = (z,0,0) := LinearMap.congr_fun hs (z,0,0)
  have h₁ : restrict y₀ = 0 := congrArg Prod.fst hy₀
  have h₂ : restrict (s (z,0,0)) = z := congrArg Prod.fst hz₀
  change lam • z + C z = e - B y₀ at hz
  apply Prod.ext
  · change (lam • restrict + B) (y₀ + s (z,0,0)) = e
    rw [map_add]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,h₁,h₂,smul_zero,zero_add]
    change B y₀ + (lam • z + C z) = e
    rw [hz]
    abel

  · change (P₁.prod P_g) (y₀ + s (z,0,0)) = (d,a)
    rw [map_add]
    have h₃ : (P₁.prod P_g) y₀ = (d,a) := congrArg Prod.snd hy₀
    have h₄ : (P₁.prod P_g) (s (z,0,0)) = 0 := congrArg Prod.snd hz₀
    simp [h₃,h₄]
#print axioms fullMultibatch_leading_three_rows
end RectangularH3.SharedSpine
namespace RectangularH3.SharedSpine
open Module LinearMap
/-- FULL_MULTIBATCH §3 (4)–(6): solving for the literal ordinary scalar
column at one label, keeping the same old core and avoiding all pinned poles. -/
theorem fullMultibatch_scalar_actual_lift
    {K Y U E Z L : Type} [Field K] [Infinite K] [DecidableEq L]
    [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] [AddCommGroup Z] [Module K Z]
    (j : L) (F0 Fl : Y →ₗ[K] U) (own : U →ₗ[K] E) (cross : Y →ₗ[K] Z)
    (poles : Set K) (hP : poles.Finite) (a : E) (b : Z)
    (honto : Function.Surjective ((own.comp F0).prod cross)) :
    ∃ (mu : K) (v : Y) (column : U × (L → K)), mu ∉ poles ∧
      column = (Fl v - mu • F0 v,Pi.single j mu) ∧ own column.1 = a ∧ cross v = b := by
  let P : Y →ₗ[K] (Fin 0 → K) := 0
  have hP₀ : Function.Surjective (((own.comp F0).prod (cross.prod P))) := by
    rintro ⟨u,v,w⟩
    obtain ⟨y,hy⟩ := honto (u,v)
    have hw : P y = w := Subsingleton.elim _ _
    have hu : own (F0 y) = u := congrArg Prod.fst hy
    have hv : cross y = v := congrArg Prod.snd hy
    exact ⟨y, Prod.ext hu (Prod.ext hv hw)⟩
  obtain ⟨mu,hmu,hs⟩ := fullMultibatch_leading_three_rows (own.comp F0) (-(own.comp Fl))
    cross P poles hP hP₀
  obtain ⟨v,hv⟩ := hs (-a,b,0)
  refine ⟨mu,v,(Fl v - mu • F0 v,Pi.single j mu), hmu,rfl,?_,congrArg (fun x : E × Z × (Fin 0 → K) => x.2.1) hv⟩
  have ha : mu • own (F0 v) - own (Fl v) = -a := by
    simpa [sub_eq_add_neg] using congrArg (fun x : E × Z × (Fin 0 → K) => x.1) hv
  rw [map_sub,map_smul]
  simpa only [neg_sub, neg_neg] using congrArg Neg.neg ha
#print axioms fullMultibatch_scalar_actual_lift
end RectangularH3.SharedSpine
namespace RectangularH3.SharedSpine
open Module LinearMap
theorem fullMultibatch_joint_evaluation_surj
    {K V L : Type} [Field K] [AddCommGroup V] [Module K V]
    [Fintype L] [DecidableEq L] (r : L → Dual K V) (hr : LinearIndependent K r) :
    Function.Surjective (LinearMap.pi r) := by
  rw [← LinearMap.dualMap_injective_iff]
  rw [← LinearMap.ker_eq_bot]
  refine (Submodule.eq_bot_iff _).mpr fun f hf => ?_
  let b := Pi.basisFun K L
  let c := fun i => f (b i)
  have h0 : (LinearMap.pi r).dualMap f = 0 := mem_ker.mp hf
  have hs (m : L → K) : ∑ i, m i • b i = m := by
    simpa [b] using b.sum_repr m
  have hc : ∑ i, c i • r i = 0 := by
    ext v
    calc
      _ = ∑ i, r i v • f (b i) := by
        simp only [LinearMap.sum_apply,LinearMap.smul_apply,c,smul_eq_mul]
        exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      _ = f (∑ i, r i v • b i) := by simp only [map_sum,map_smul]
      _ = f (fun i => r i v) := by rw [hs]
      _ = 0 := LinearMap.congr_fun h0 v
  have hzero := (Fintype.linearIndependent_iff.mp hr) c hc
  apply LinearMap.ext
  intro m
  rw [← hs m, map_sum]
  simp [map_smul,show ∀ i, f (b i) = 0 from hzero]
#print axioms fullMultibatch_joint_evaluation_surj
end RectangularH3.SharedSpine
