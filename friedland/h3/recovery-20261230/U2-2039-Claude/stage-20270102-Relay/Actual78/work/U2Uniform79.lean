import U2Odd79
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3100000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly

variable {d p h:ℕ} {s:C m} {x y:ℂ}

def Uniform (p d:ℕ) (s:C m) (y:ℂ) (W E:Submodule ℂ (C m)) :=
  ∀ I:Finset (Fin m), 2*d+I.card≤p → Disjoint (baseCols I) (W ⊔ E.map (diagonal (weight s y)))

theorem two_weights (W:Submodule ℂ (C m)) (ss:Slopes s x y)
    (dj:Disjoint W (W.map (diagonal (weight s y)))) :
    Disjoint (W.map (diagonal (weight s x))) (W.map (diagonal (weight s y))) := by
  obtain ⟨_,nx,ny,ne⟩:=ss
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨u,hu,rfl⟩ he
  obtain ⟨v,hv,eq⟩:=he
  let w:=diagonal (weight s x) u
  have val:(y-x) • w=u-v:=by
    funext i
    have a:u i=(s i-x)*w i:=by
      change u i=(s i-x)*((s i-x)⁻¹*u i)
      rw [mul_inv_cancel_left₀ (sub_ne_zero.mpr (nx i))]
    have b:v i=(s i-y)*w i:=by
      change _=(s i-y)*diagonal (weight s x) u i
      rw [←eq]
      change v i=(s i-y)*((s i-y)⁻¹*v i)
      rw [mul_inv_cancel_left₀ (sub_ne_zero.mpr (ny i))]
    rw [Pi.smul_apply,Pi.sub_apply,a,b,smul_eq_mul]
    ring
  have hw:w∈W:=by
    have h:=W.smul_mem (y-x)⁻¹ (W.sub_mem hu hv)
    rw [←val,inv_smul_smul₀ (sub_ne_zero.mpr ne.symm)] at h
    exact h
  exact Submodule.disjoint_def.mp dj _ hw ⟨v,hv,eq⟩

theorem odd_uniform (hp:p≤m) (hs:Function.Injective s) (ny:∀i,s i≠y) (le:h≤d) :
    Uniform p d s y (odds p s y d) (odds p s y h) := by
  intro I room
  have u:=Submodule.map_mono (f:=diagonal (weight s y)) (odd_mono (p:=p) (s:=s) (y:=y) le)
  rw [shift_down (d:=d) ny] at u
  exact (clear hp hs y I room).mono_right (sup_le_sup le_rfl u)

theorem odd_no_axis (hp:p≤m) (bd:2*d<p) (hs:Function.Injective s) (y:ℂ) (i:Fin m) :
    Pi.single i (1:ℂ)∉odds p s y d := by
  intro mem
  have dj:=clear hp hs y {i} (d:=d) (by simp;omega)
  have z:=Submodule.disjoint_def.mp dj (Pi.single i (1:ℂ))
    (Submodule.subset_span ⟨⟨i,by simp⟩,rfl⟩) (Submodule.mem_sup_left mem)
  have :=congrFun z i
  simp at this

theorem odd_support (w:C m) (hw:w∈odds p s y d) (i:Fin m) (hi:p ≤ i.val) : w i=0 := by
  have le:odds p s y d≤(LinearMap.proj i : C m →ₗ[ℂ] ℂ).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    change powRow p s y _ i=0
    simp [powRow,hi.not_gt]
  exact LinearMap.mem_ker.mp (le hw)

#print axioms two_weights
#print axioms odd_uniform
#print axioms odd_no_axis
#print axioms odd_support
end Receiver79
end
end RectangularH3.U2Jan.High77
