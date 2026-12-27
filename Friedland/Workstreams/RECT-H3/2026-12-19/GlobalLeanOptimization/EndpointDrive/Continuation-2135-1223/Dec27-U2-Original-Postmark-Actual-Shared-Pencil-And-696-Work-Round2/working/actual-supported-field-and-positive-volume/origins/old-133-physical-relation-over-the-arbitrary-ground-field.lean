import PhysicalGaleRaw2135
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Ring
namespace RectangularH3.Gale.RawArbitraryFieldDimensionDec26
open Module LinearMap Submodule
open scoped BigOperators
noncomputable section
abbrev Bank (K:Type*) (a b:ℕ):=Fin b→Fin a→K
def cell{K:Type*}[Field K]{a b:ℕ}(j:Fin b)(i:Fin a):Bank K a b→ₗ[K]K:=
  { toFun:=fun F=>F j i, map_add':=fun _ _=>rfl, map_smul':=fun _ _=>rfl }
def leftAt{K:Type*}[Field K]{a b:ℕ}(x:Fin a→K)(j:Fin b):Bank K a b→ₗ[K]K:=∑i,x i • cell j i
def rightAt{K:Type*}[Field K]{a b:ℕ}(y:Fin b→K)(i:Fin a):Bank K a b→ₗ[K]K:=∑j,y j • cell j i
def point{K:Type*}[Field K]{a b:ℕ}(x:Fin a→K)(y:Fin b→K):Bank K a b→ₗ[K]K:=∑j,y j • leftAt x j
def allmarks{K:Type*}[Field K]{a b r:ℕ}(x:Fin r→Fin a→K)(y:Fin r→Fin b→K):Bank K a b→ₗ[K](Fin r→K):=LinearMap.pi (fun z=>point (x z) (y z))
def full{K:Type*}[Field K]{a b r:ℕ}(x:Fin r→Fin a→K)(y:Fin r→Fin b→K):Submodule K (Bank K a b):=ker (allmarks x y)
def both{K:Type*}[Field K]{a b r:ℕ}(x:Fin r→Fin a→K)(y:Fin r→Fin b→K)(t:Fin r):Submodule K (Bank K a b):=full x y ⊓ (ker (LinearMap.pi (fun j=>leftAt (x t) j)) ⊓ ker (LinearMap.pi (fun i=>rightAt (y t) i)))
@[simp] theorem left_apply{K:Type*}[Field K]{a b:ℕ}(x:Fin a→K)(j:Fin b)(F:Bank K a b):leftAt x j F=∑i,x i*F j i:=by simp [leftAt,cell]
@[simp] theorem right_apply{K:Type*}[Field K]{a b:ℕ}(y:Fin b→K)(i:Fin a)(F:Bank K a b):rightAt y i F=∑j,y j*F j i:=by simp [rightAt,cell]
@[simp] theorem point_apply{K:Type*}[Field K]{a b:ℕ}(x:Fin a→K)(y:Fin b→K)(F:Bank K a b):point x y F=∑j,y j*(∑i,x i*F j i):=by simp [point]
/-- Every actual original finite-field raw hit obeys a bound in its *own*
mark-evaluation annihilator. No assumption that its marks are generic. -/
theorem true_raw_original_field_imposes_its_actual_summed_owner_dimensions_inside_the_same_global_mark_annihilator_dec26
    {K:Type*}[Field K]{a b r t k:ℕ}(e:Fin t↪Fin r)(G:Fin k→Fin t→K)
    (x:Fin r→Fin a→K)(y:Fin r→Fin b→K)(raw:RawFieldDirect2135 e G x y):
    (∑i,finrank K (both x y (e i)))≤k*finrank K (full x y):=by
  classical
  let N:=full x y
  let P(i:Fin t):=both x y (e i)
  let inj (i:Fin t):P i→ₗ[K]N:=Submodule.inclusion inf_le_left
  let bank:(∀i,P i)→ₗ[K](Fin k→N):=LinearMap.pi (fun j=>∑i,G j i • (inj i).comp (LinearMap.proj i))
  have read (v:∀i,P i)(j:Fin k)(b':Fin b)(a':Fin a):
      (bank v j).val b' a'=∑i,G j i*(v i).val b' a':=by
    simp [bank,inj,Finset.sum_apply]; rfl
  have direct:Function.Injective bank:=by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hz
    have whole(i:Fin t):((v i):Bank K a b)=0:=by
      apply raw (fun i=>(v i).val)
      · intro i z
        have ha:=congrFun ((v i).property.1 : allmarks x y (v i).val=0) z
        simpa only [allmarks,LinearMap.pi_apply,point_apply,Pi.zero_apply] using ha
      · intro i h
        have rv:=congrFun ((v i).property.2.2 : (LinearMap.pi (fun h=>rightAt (y (e i)) h)) (v i).val=0) h
        simpa only [LinearMap.pi_apply,right_apply,Pi.zero_apply] using rv
      · intro i j
        have lv:=congrFun ((v i).property.2.1 : (LinearMap.pi (fun j=>leftAt (x (e i)) j)) (v i).val=0) j
        simpa only [LinearMap.pi_apply,left_apply,Pi.zero_apply] using lv
      · intro j b' a';rw [←read,hz];rfl
    funext i;exact Subtype.ext (whole i)
  have rank:=LinearMap.finrank_le_finrank_of_injective direct
  simpa only [Module.finrank_pi_fintype,Module.finrank_pi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,P,N] using rank
#print axioms true_raw_original_field_imposes_its_actual_summed_owner_dimensions_inside_the_same_global_mark_annihilator_dec26
end
end RectangularH3.Gale.RawArbitraryFieldDimensionDec26
