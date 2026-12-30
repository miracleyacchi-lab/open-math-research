import Mathlib.LinearAlgebra.Matrix.ToLin

/- Generic exact routed joint block rank lemma for the strong50 interface.
   Actual hypotheses must come from the literal shared roster and true
   mixed-cell probes, not from arbitrary independent normal assignments. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K I L Q T : Type*} [CommRing K]
variable [Fintype I] [Fintype L]
variable [DecidableEq I] [DecidableEq Q]

/-- First block routes each owner coefficient to its actual global cell;
    second block records owner-local evaluated rows. -/
def routedJoint (idx : I→L→Q) (M : I→Matrix T L K) : Matrix (Q⊕(I×T)) (I×L) K :=
  fun j it => match j with
    | .inl q => if idx it.1 it.2=q then 1 else 0
    | .inr ir => if it.1=ir.1 then M ir.1 ir.2 it.2 else 0

/-- If private rows have unique global labels, the routing equations kill
    them. Only the actual shared rows remain, where owner-wise injectivity
    (e.g. 2h true mixed probe rows) suffices. No claim on arbitrary shared
    row assignment and no dependence on the private row numerical values. -/
theorem routedJoint_injective (idx : I→L→Q) (M : I→Matrix T L K)
    (priv : I→L→Prop)
    (unique : ∀ i l, priv i l → ∀ j m, idx j m=idx i l → (j,m)=(i,l))
    (shared_inj : ∀ i, ∀ w : L→K, (∀ l,priv i l → w l=0) → (M i).mulVec w = 0 → w=0) :
    Function.Injective (routedJoint idx M).mulVec := by
  classical
  have ker (v : I×L→K) (hv : (routedJoint idx M).mulVec v=0) : v=0 := by
    have privateZero (i : I) (l : L) (hl : priv i l) : v (i,l)=0 := by
      have h := congrFun hv (.inl (idx i l))
      change (∑ it : I×L,(if idx it.1 it.2=idx i l then 1 else 0)*v it)=0 at h
      rw [Finset.sum_eq_single (i,l)] at h
      · simpa using h
      · intro it _ ne
        have no : idx it.1 it.2≠idx i l := by
          intro eq
          exact ne (unique i l hl it.1 it.2 eq)
        simp [no]
      · simp
    have ownerZero (i : I) : (M i).mulVec (fun l=>v (i,l)) = 0 := by
      funext t
      have h := congrFun hv (.inr (i,t))
      change (∑ it : I×L,(if it.1=i then M i t it.2 else 0)*v it)=0 at h
      rw [Fintype.sum_prod_type,Finset.sum_eq_single i] at h
      · simpa [Matrix.mulVec,dotProduct] using h
      · intro j _ ne
        simp [ne]
      · simp
    funext it
    have e := shared_inj it.1 (fun l=>v (it.1,l)) (privateZero it.1) (ownerZero it.1)
    exact congrFun e it.2
  intro x y hxy
  have e : (routedJoint idx M).mulVec (x-y)=0 := by
    rw [Matrix.mulVec_sub,hxy,sub_self]
  exact sub_eq_zero.mp (ker _ e)

#print axioms routedJoint_injective
end RectangularH3.FBOriginalV24
