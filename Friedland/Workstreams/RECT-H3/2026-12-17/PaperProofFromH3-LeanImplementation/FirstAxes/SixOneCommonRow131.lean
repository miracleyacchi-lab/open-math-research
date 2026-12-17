import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! SIX_ONE §2's simultaneous two-full-target common-row normalization,
at one actual omitted mark; there is no genericity or rank assertion here. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators

section
variable {F : Type*} [Field F]
variable {V W₁ W₂ : Type*}
variable [AddCommGroup V] [Module F V]
variable [AddCommGroup W₁] [Module F W₁]
variable [AddCommGroup W₂] [Module F W₂]

/-- Both scalar proportionality constants are forced by the *same* row. -/
theorem two_target_same_scalar (P : V →ₗ[F] W₁) (Q : V →ₗ[F] W₂)
    (f : W₁ →ₗ[F] F) (g : W₂ →ₗ[F] F) (l : V →ₗ[F] F)
    (hf : f.comp P = l) (hg : g.comp Q = l)
    {mark u : V} (hm : l mark = 1) {x y : F}
    (hP : P u = x • P mark) (hQ : Q u = y • Q mark) :
    x = l u ∧ y = l u := by
  have eP (v : V) : f (P v) = l v := DFunLike.congr_fun hf v
  have eQ (v : V) : g (Q v) = l v := DFunLike.congr_fun hg v
  constructor
  · have h := congrArg f hP
    rw [eP, map_smul, eP, hm, smul_eq_mul, mul_one] at h
    exact h.symm
  · have h := congrArg g hQ
    rw [eQ, map_smul, eQ, hm, smul_eq_mul, mul_one] at h
    exact h.symm

/-- The divided proportionality equations become the simultaneous kernel
equations, with the common scalar actually removed in the input. -/
theorem two_target_proportional_iff (P : V →ₗ[F] W₁) (Q : V →ₗ[F] W₂)
    (f : W₁ →ₗ[F] F) (g : W₂ →ₗ[F] F) (l : V →ₗ[F] F)
    (hf : f.comp P = l) (hg : g.comp Q = l)
    {mark u : V} (hm : l mark = 1) :
    ((∃ x : F, P u = x • P mark) ∧ (∃ y : F, Q u = y • Q mark)) ↔
    u - l u • mark ∈ LinearMap.ker P ⊓ LinearMap.ker Q := by
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    map_sub, map_sub, map_smul, map_smul, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨⟨x,hP⟩,⟨y,hQ⟩⟩
    obtain ⟨hx, hy⟩ := two_target_same_scalar P Q f g l hf hg hm hP hQ
    exact ⟨hx ▸ hP, hy ▸ hQ⟩
  · exact fun h => ⟨⟨l u,h.1⟩,⟨l u,h.2⟩⟩
end

section
variable {F : Type*} [Field F]
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {W₁ W₂ : Type*} [AddCommGroup W₁] [Module F W₁]
variable [AddCommGroup W₂] [Module F W₂]

noncomputable def oneRow : (I → F) →ₗ[F] F :=
  ∑ k, LinearMap.proj k

omit [DecidableEq I] in
theorem oneRow_apply (z : I → F) : oneRow z = ∑ k, z k := by
  simp only [oneRow, LinearMap.sum_apply, LinearMap.proj_apply]

theorem oneRow_mark (j : I) : (oneRow (F := F)) (Pi.single j 1) = 1 := by
  simp [oneRow_apply]

/-- Actual omitted-coordinate normalized coefficient vectors are in bijection
with the fixed common kernel. This proves independence of the kernel line
from the omitted label in precisely the sense used by SIX_ONE §2. -/
noncomputable def two_target_omit_equiv
    (P : (I → F) →ₗ[F] W₁) (Q : (I → F) →ₗ[F] W₂)
    (f : W₁ →ₗ[F] F) (g : W₂ →ₗ[F] F)
    (hf : f.comp P = oneRow) (hg : g.comp Q = oneRow) (j : I) :
    (↥(LinearMap.ker P ⊓ LinearMap.ker Q)) ≃
      {u : I → F // u j = 0 ∧
        (∃ x : F, P u = x • P (Pi.single j 1)) ∧
        (∃ y : F, Q u = y • Q (Pi.single j 1))} := by
  let e : I → F := Pi.single j 1
  have hej : e j = 1 := Pi.single_eq_same j 1
  have he : oneRow e = 1 := oneRow_mark j
  have hn {z : I → F} (h : z ∈ LinearMap.ker P ⊓ LinearMap.ker Q) :
      oneRow z = 0 := by
    have hp : P z = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp h).1
    rw [← hf, LinearMap.comp_apply, hp, map_zero]
  have erase_j (z : I → F) : (z - z j • e) j = 0 := by
    simp [hej]
  have sum_erase (z : I → F) (hz : oneRow z = 0) : oneRow (z - z j • e) = -z j := by
    rw [map_sub, map_smul, hz, he, smul_eq_mul, mul_one, zero_sub]
  exact
    { toFun := fun ⟨z,hz⟩ =>
        ⟨z - z j • e, erase_j z, by
          obtain ⟨hp,hq⟩ := Submodule.mem_inf.mp hz
          change P z = 0 at hp
          change Q z = 0 at hq
          refine ⟨⟨-z j,?_⟩,⟨-z j,?_⟩⟩
          · simp only [e, map_sub,map_smul,hp,zero_sub,neg_smul]
          · simp only [e, map_sub,map_smul,hq,zero_sub,neg_smul]⟩
      invFun := fun ⟨u,hu⟩ =>
        ⟨u - oneRow u • e,
          (two_target_proportional_iff P Q f g oneRow hf hg he).mp hu.2⟩
      left_inv := fun ⟨z,hz⟩ => by
        apply Subtype.ext
        change ((z - z j • e) - oneRow (z - z j • e) • e) = z
        rw [sum_erase z (hn hz), neg_smul, sub_neg_eq_add, sub_add_cancel]
      right_inv := fun ⟨u,hu⟩ => by
        apply Subtype.ext
        change ((u - oneRow u • e) - (u - oneRow u • e) j • e) = u
        have hj : (u - oneRow u • e) j = -oneRow u := by simp [hu.1,hej]
        rw [hj, neg_smul, sub_neg_eq_add, sub_add_cancel] }

end

#print axioms two_target_same_scalar
#print axioms two_target_proportional_iff
#print axioms two_target_omit_equiv
end RectangularH3.FirstAxes.SixOne
