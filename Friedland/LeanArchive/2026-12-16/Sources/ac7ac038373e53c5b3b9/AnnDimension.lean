import NodalGeneric
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Exact radial equations plus all but one derivative in each arm.
The two omitted derivatives are forced when the respective anchor
coordinate is nonzero. This explains the universal lower bound on each
moving marked normal space in the odd second-normal layer. -/
namespace RectangularH3.Gale
open Nodal
noncomputable section
variable {A B R : Type*} [Fintype A] [Fintype B] [Fintype R]

abbrev Except {T : Type*} (a : T) := { j : T // j ≠ a }

def radial (x : R → A → ℂ) (y : R → B → ℂ) (F : B → A → ℂ) (q : R) : ℂ :=
  ∑ j, y q j * (∑ i, x q i * F j i)

def armA (y : R → B → ℂ) (p : R) (F : B → A → ℂ) (i : A) : ℂ :=
  ∑ j, y p j * F j i

def armB (x : R → A → ℂ) (p : R) (F : B → A → ℂ) (j : B) : ℂ :=
  ∑ i, x p i * F j i

omit [Fintype R] in
theorem reconstruct_left (x : R → A → ℂ) (y : R → B → ℂ) (p : R) (F : B → A → ℂ) :
    radial x y F p = ∑ i, x p i * armA y p F i := by
  simp only [radial,armA,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

def compressed (x : R → A → ℂ) (y : R → B → ℂ) (p : R) (a : A) (b : B) :
    (B → A → ℂ) →ₗ[ℂ] ((R ⊕ (Except a ⊕ Except b)) → ℂ) where
  toFun F c := c.elim (radial x y F) (Sum.elim (fun (i : Except a) => armA y p F i.val) (fun (j : Except b) => armB x p F j.val))
  map_add' F G := by
    funext c
    rcases c with q|i|j <;>
      simp [radial,armA,armB,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' z F := by
    funext c
    rcases c with q|i|j <;>
      simp [radial,armA,armB,Pi.smul_apply,smul_eq_mul,mul_left_comm,Finset.mul_sum]

omit [Fintype R] in
theorem compressed_ker (x : R → A → ℂ) (y : R → B → ℂ) (p : R) (a : A) (b : B)
    (hx : x p a ≠ 0) (hy : y p b ≠ 0) (F : B → A → ℂ) :
    F ∈ LinearMap.ker (compressed x y p a b) ↔ Ann x y p F := by
  classical
  change (compressed x y p a b) F = 0 ↔ _
  constructor
  · intro h
    have hr (q : R) : radial x y F q = 0 := congrFun h (.inl q)
    have ha (i : A) (hi : i ≠ a) : armA y p F i = 0 := congrFun h (.inr (.inl ⟨i,hi⟩))
    have hb (j : B) (hj : j ≠ b) : armB x p F j = 0 := congrFun h (.inr (.inr ⟨j,hj⟩))
    refine ⟨hr,?_,?_⟩
    · intro i
      by_cases hi : i=a
      · subst i
        have he := hr p
        rw [reconstruct_left,Finset.sum_eq_single a] at he
        · exact (mul_eq_zero.mp he).resolve_left hx
        · intro i _ hi; rw [ha i hi,mul_zero]
        · simp
      · exact ha i hi
    · intro j
      by_cases hj : j=b
      · subst j
        have he := hr p
        change (∑ j, y p j * armB x p F j) = 0 at he
        rw [Finset.sum_eq_single b] at he
        · exact (mul_eq_zero.mp he).resolve_left hy
        · intro j _ hj; rw [hb j hj,mul_zero]
        · simp
      · exact hb j hj
  · rintro ⟨hr,ha,hb⟩
    funext q
    rcases q with q|i|j
    · exact hr q
    · exact ha i.val
    · exact hb j.val

theorem except_card {T : Type*} [Fintype T] [DecidableEq T] (u : T) :
    Fintype.card (Except u) = Fintype.card T - 1 := by
  classical
  change Fintype.card (↥(({u} : Set T)ᶜ)) = _
  rw [Fintype.card_compl_set]
  simp

theorem compressed_dim_ge (x : R → A → ℂ) (y : R → B → ℂ) (p : R) (a : A) (b : B)
    {k : ℕ} (hk : Fintype.card R + (Fintype.card A-1) + (Fintype.card B-1) + k ≤
      Fintype.card A * Fintype.card B) :
    k ≤ Module.finrank ℂ (LinearMap.ker (compressed x y p a b)) := by
  classical
  let M := compressed x y p a b
  have hr := M.finrank_range_add_finrank_ker
  have hmax := Submodule.finrank_le (LinearMap.range M)
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,except_card] at hmax
  rw [Module.finrank_pi_fintype] at hr
  simp only [Module.finrank_fintype_fun_eq_card,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hr
  change _ = Fintype.card B * Fintype.card A at hr
  rw [Nat.mul_comm (Fintype.card B) (Fintype.card A)] at hr
  change k ≤ Module.finrank ℂ (LinearMap.ker M)
  omega

#print axioms compressed_ker
#print axioms compressed_dim_ge
end
end RectangularH3.Gale
