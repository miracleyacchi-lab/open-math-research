import U2Axes79
import Mathlib.LinearAlgebra.Vandermonde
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

def powRow (p:ℕ) (s:C m) (y:ℂ) (n:ℕ) : C m :=
  fun i => if i.val<p then (s i-y)^n else 0

def powers (p:ℕ) (s:C m) (y:ℂ) (n:ℕ) (j:Fin n) := powRow p s y j.val

theorem off_axes (hp:p≤m) (hs:Function.Injective s) (I:Finset (Fin m)) (size:n+I.card≤p) (y:ℂ) :
    LinearIndependent ℂ (powers p s y n) ∧
    Disjoint (baseCols I) (span ℂ (Set.range (powers p s y n))) := by
  let A:=Finset.univ.image (Fin.castLE hp)
  have ha:A.card=p:=by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hp),Finset.card_fin]
  have len : Fintype.card (Fin n)≤Fintype.card ↥(A \ I) := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact le_trans (by omega:n≤A.card-I.card) (Finset.le_card_sdiff I A)
  obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le len
  let f:Fin n → Fin m:=fun j=>(e j).val
  have mem (j:Fin n): (f j).val<p ∧ f j∉I:=by
    obtain ⟨h,b⟩:=Finset.mem_sdiff.mp (e j).property
    refine ⟨?_,b⟩
    change f j∈A at h
    obtain ⟨l,_,eq⟩:=Finset.mem_image.mp h
    rw [←eq]
    exact l.isLt
  let F:C m →ₗ[ℂ] C n:={toFun:=fun w i=>w (f i),map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
  let z:Fin n → ℂ:=fun j=>s (f j)-y
  have iz:Function.Injective z:=by
    intro i j h
    exact e.injective (Subtype.ext (hs (sub_left_inj.mp h)))
  have eq:F ∘ powers p s y n=fun j=>(Matrix.vandermonde z).transpose j:=by
    funext j i
    change powRow p s y j.val (f i)=z i^j.val
    rw [powRow,if_pos (mem i).1]
  have li:LinearIndependent ℂ (F ∘ powers p s y n):=by
    rw [eq]
    apply Matrix.linearIndependent_rows_of_det_ne_zero
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr iz
  have blank:baseCols I≤F.ker:=by
    apply Submodule.span_le.mpr
    rintro w ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext r
    exact Pi.single_eq_of_ne (show f r≠j.val from fun t=>(mem r).2 (t.symm ▸ j.2)) _
  refine ⟨LinearIndependent.of_comp F li,Submodule.disjoint_def.mpr ?_⟩
  intro w hw hn
  have val:=LinearMap.mem_ker.mp (blank hw)
  rw [←Finsupp.range_linearCombination] at hn
  obtain ⟨u,rfl⟩:=hn
  have hu:u=0:=by
    apply linearIndependent_iff.mp li
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,Function.comp_apply] using val
  rw [hu,map_zero]

#print axioms off_axes
end Receiver79
end
end RectangularH3.U2Jan.High77
