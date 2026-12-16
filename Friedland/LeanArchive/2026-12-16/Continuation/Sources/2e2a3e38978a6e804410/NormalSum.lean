import MarkMatrix

/-! Actual marked receiver sum and its dimension. -/
namespace RectangularH3.Gale
open Nodal
noncomputable section

variable {A B R S : Type*} [Fintype A] [Fintype B] [Fintype S]
variable [DecidableEq A] [DecidableEq B]
variable (z : Vars A B R → ℂ) (s : S → R)

abbrev NormalList := ∀ t : S, normal z (s t)

def sumNormals : NormalList z s →ₗ[ℂ] Forms A B where
  toFun u := ∑ t, (u t).val
  map_add' u v := by
    change (∑ t, ((u t).val+(v t).val)) = _
    exact Finset.sum_add_distrib
  map_smul' t u := by
    change (∑ j, t • (u j).val) = t • ∑ j, (u j).val
    exact Finset.smul_sum.symm

def normalSum : Submodule ℂ (Forms A B) := LinearMap.range (sumNormals z s)

theorem normalSum_le_rad : normalSum z s ≤ radSpace z := by
  rintro _ ⟨u,rfl⟩
  exact (radSpace z).sum_mem (fun t _ => normal_le_rad z (s t) (u t).property)

theorem normalSum_injective (h : Direct s (Xat z) (Yat z)) :
    Function.Injective (sumNormals z s) := by
  intro u v hEq
  let w := u-v
  have hzero : sumNormals z s w = 0 := by rw [show w=u-v from rfl,map_sub,hEq,sub_self]
  have ha (t : S) : Ann (Xat z) (Yat z) (s t) (fun j i => (w t).val (j,i)) :=
    (normal_iff z _ _).mp (w t).property
  have hz (j : B) (i : A) : ∑ t, (w t).val (j,i) = 0 := by
    simpa only [sumNormals,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.zero_apply] using congrFun hzero (j,i)
  apply sub_eq_zero.mp
  funext t
  apply Subtype.ext
  funext ⟨j,i⟩
  exact congrFun (congrFun (h _ ha hz t) j) i

theorem normalSum_dim (h : Direct s (Xat z) (Yat z)) :
    Module.finrank ℂ (normalSum z s) =
      ∑ t, Module.finrank ℂ (normal z (s t)) := by
  let e := LinearEquiv.ofInjective (sumNormals z s) (normalSum_injective z s h)
  rw [show Module.finrank ℂ (normalSum z s) = Module.finrank ℂ (NormalList z s) from
    e.finrank_eq.symm,Module.finrank_pi_fintype]

theorem normalSum_ge (h : Direct s (Xat z) (Yat z))
    (hl : ∀ t, 2 ≤ Module.finrank ℂ (normal z (s t))) :
    2 * Fintype.card S ≤ Module.finrank ℂ (normalSum z s) := by
  rw [normalSum_dim z s h]
  have ht : (∑ _ : S, 2) ≤ ∑ t, Module.finrank ℂ (normal z (s t)) :=
    Finset.sum_le_sum (fun t _ => hl t)
  simpa [Nat.mul_comm] using ht

theorem small_mark_exists (h : Direct s (Xat z) (Yat z))
    (hc : 2 ≤ Fintype.card S) (hw : Module.finrank ℂ (radSpace z) ≤ 2*Fintype.card S+1) :
    ∃ t, Module.finrank ℂ (normal z (s t)) ≤ 2 := by
  by_contra! hn
  have hlt : (∑ _ : S, 3) ≤ ∑ t, Module.finrank ℂ (normal z (s t)) :=
    Finset.sum_le_sum (fun t _ => hn t)
  have hle := (Submodule.finrank_mono (normalSum_le_rad z s)).trans hw
  rw [normalSum_dim z s h] at hle
  have hh : 3*Fintype.card S ≤ 2*Fintype.card S+1 := by
    simpa [Nat.mul_comm] using hlt.trans hle
  omega

#print axioms normalSum_dim
#print axioms small_mark_exists
end
end RectangularH3.Gale
