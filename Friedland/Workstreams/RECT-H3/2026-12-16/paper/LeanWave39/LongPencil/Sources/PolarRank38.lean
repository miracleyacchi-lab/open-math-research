import MinimalPolar38
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Rank of a polar form and its restriction to a candidate contact space.
The two components are counted by a kernel and its quotient; there is
no assumption about complementary position inside the contact space. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b : ℕ} {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

theorem rdim_swap38 (F : Fin a → Fin b → ℂ) :
    rdim38 (fun j i => F i j) = rdim38 F := by
  let A : Matrix (Fin a) (Fin b) ℂ := Matrix.of F
  have h := Matrix.rank_transpose A
  rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row] at h
  exact h

theorem polar_cross38 (D : X →ₗ[ℂ] Module.Dual ℂ X)
    (v : Fin a → X) (w : Fin b → X) (F : Fin a → Fin b → ℂ)
    (hvw : ∀ i j, D (v i) (w j) = F i j)
    (hwv : ∀ i j, D (w j) (v i) = F i j)
    (hww : ∀ j k, D (w j) (w k) = 0) :
    2*rdim38 F ≤ finrank ℂ (LinearMap.range D) := by
  let Z := LinearMap.range D
  let T : Z →ₗ[ℂ] (Fin b → ℂ) :=
    { toFun := fun f j => f.val (w j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let U : LinearMap.ker T →ₗ[ℂ] (Fin a → ℂ) :=
    { toFun := fun f i => f.val.val (v i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ht : Submodule.span ℂ (Set.range F) ≤ LinearMap.range T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨D.rangeRestrict (v i),funext (hvw i)⟩
  have hu : Submodule.span ℂ (Set.range (fun j i => F i j)) ≤ LinearMap.range U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨D.rangeRestrict (w j),LinearMap.mem_ker.mpr (funext (hww j))⟩,
      funext (fun i => hwv i j)⟩
  have h₁ : rdim38 F ≤ finrank ℂ (LinearMap.range T) := Submodule.finrank_mono ht
  have h₂ : rdim38 F ≤ finrank ℂ (LinearMap.ker T) := by
    rw [← rdim_swap38 F]
    exact (Submodule.finrank_mono hu).trans (LinearMap.finrank_range_le U)
  rw [two_mul]
  exact (Nat.add_le_add h₁ h₂).trans_eq (T.finrank_range_add_finrank_ker)

theorem polar_restrict38 (D : X →ₗ[ℂ] Module.Dual ℂ X)
    (S : Submodule ℂ X) (K : Submodule ℂ S)
    (h : ∀ x : K, ∀ y : S, D x.val.val y.val = 0) :
    finrank ℂ (LinearMap.range D) + finrank ℂ S + finrank ℂ K ≤ 2*finrank ℂ X := by
  let e := S.subtype.comp K.subtype
  let f := D.comp e
  have he : Function.Injective e := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hf : LinearMap.range f ≤ S.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    exact h x ⟨y,hy⟩
  have hk : finrank ℂ (LinearMap.ker f) ≤ finrank ℂ (LinearMap.ker D) := by
    let g := (e.comp (LinearMap.ker f).subtype).codRestrict (LinearMap.ker D)
      (fun x => x.property)
    have hg : Function.Injective g := by
      intro x y heq
      have heq₀ : (g x).val = (g y).val := congrArg (fun v : LinearMap.ker D => v.val) heq
      exact Subtype.ext (he heq₀)
    exact LinearMap.finrank_le_finrank_of_injective hg
  have h₁ := Submodule.finrank_mono hf
  have h₂ := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  have h₃ := f.finrank_range_add_finrank_ker
  have h₄ := D.finrank_range_add_finrank_ker
  omega

section
variable {r : ℕ}

def unit38 (i : Fin a) (j : Fin b) : Pair31 a b :=
  fun l k => if j=l then if i=k then 1 else 0 else 0

def array38 (P : Pair31 a b →ₗ[ℂ] ℂ) (i : Fin a) (j : Fin b) := P (unit38 i j)

theorem array_sum38 (P : Pair31 a b →ₗ[ℂ] ℂ) (x : Pair31 a b) :
    P x = ∑ j, ∑ i, x j i * array38 P i j := by
  have he : x = ∑ j, ∑ i, x j i • unit38 i j := by
    funext l k
    simp [Finset.sum_apply,unit38,mul_ite]
  calc
    P x = P (∑ j, ∑ i, x j i • unit38 i j) := congrArg P he
    _ = _ := by simp [map_sum,array38]

theorem array_ne38 (P : Pair31 a b →ₗ[ℂ] ℂ) (hp : P ≠ 0) : array38 P ≠ 0 := by
  intro h
  apply hp
  apply LinearMap.ext
  intro x
  rw [array_sum38,h]
  simp

theorem array_cost38 (P : Pair31 a b →ₗ[ℂ] ℂ) (hp : P ≠ 0)
    (z : Marks25 r a b → ℂ)
    (hz : PolarMark38 z)
    (h : ∀ i, P (Radial25 z i) = 0) :
    r < rdim38 (array38 P)*b+(a-rdim38 (array38 P))*rdim38 (array38 P) := by
  apply hz _ (array_ne38 P hp)
  intro i
  rw [← h i,array_sum38]
  unfold pairValue33 dot33
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Radial25,Function.comp_apply]
  ring

theorem array_single38 (P : Pair31 a b →ₗ[ℂ] ℂ) (j : Fin b) (x : Fin a → ℂ) :
    P (Pi.single j x) = ∑ i, array38 P i j * x i := by
  rw [array_sum38,Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp
#print axioms array_cost38
#print axioms array_single38
end

#print axioms rdim_swap38
#print axioms polar_cross38
#print axioms polar_restrict38
end
end RectangularH3.FortyEight
