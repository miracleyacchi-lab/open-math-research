import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.Sum

/- A coordinate receiver quotient genuinely comes from complementary pure
   coordinate radials. This is exact algebra on the real cell basis;
   a fixed marked cell must lie in the complement. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K C E : Type*} [CommRing K] [Fintype C] [Fintype E] [DecidableEq C]

abbrev Unselected (sel:E↪C):= {c:C // ∀ e:E,sel e≠c}

def receiverSelect (sel:E↪C) : Matrix E C K :=fun e c=>if sel e=c then 1 else 0
noncomputable def receiverRadial (sel:E↪C) : Matrix C (Unselected sel) K :=fun c u=>if c=u.val then 1 else 0

/-- The true coordinate projection evaluates exactly at its chosen cells. -/
omit [Fintype E] in
theorem receiverSelect_mulVec (sel:E↪C) (x:C→K) (e:E) :
    (receiverSelect sel).mulVec x e=x (sel e) := by
  classical
  change (∑ c:C,(if sel e=c then 1 else 0)*x c)=_
  rw [Finset.sum_eq_single (sel e)]
  · simp
  · intro c _ h; simp [Ne.symm h]
  · simp

omit [Fintype E] in
theorem receiverSelect_onto (sel:E↪C) : Function.Surjective (receiverSelect (K:=K) sel).mulVec := by
  classical
  intro v
  refine ⟨Function.extend sel v (fun _=>0),?_⟩
  funext e
  rw [receiverSelect_mulVec]
  exact sel.injective.extend_apply _ _ _

/-- Complement cells are a genuine basis of the annihilated coordinate
    span. Any fixed marked coordinate satisfying hfix is one literal
    member of this list, not an unowned replacement. -/
omit [Fintype E] in
theorem receiver_coordinate_kernel (sel:E↪C) (x:C→K)
    (hx:(receiverSelect (K:=K) sel).mulVec x=0) :
    letI : Fintype (Unselected sel):=Fintype.ofFinite _
    ∃ v:Unselected sel→K,(receiverRadial sel).mulVec v=x := by
  classical
  letI : Fintype (Unselected sel):=Fintype.ofFinite _
  let v:Unselected sel→K:=fun u=>x u.val
  refine ⟨v,?_⟩
  funext c
  change (∑ u:Unselected sel,(if c=u.val then 1 else 0)*v u)=x c
  by_cases h:∃e:E,sel e=c
  · obtain ⟨e,he⟩:=h
    have z:=congrFun hx e
    rw [receiverSelect_mulVec,he] at z
    have sum0:(∑ u:Unselected sel,(if c=u.val then (1:K) else 0)*v u)=0 := by
      apply Finset.sum_eq_zero
      intro u _
      have ne:c≠u.val:=fun eq=>u.property e (he.trans eq)
      simp [ne]
    exact sum0.trans z.symm
  · have hc:∀e:E,sel e≠c:=fun e eq=>h ⟨e,eq⟩
    rw [Finset.sum_eq_single (⟨c,hc⟩:Unselected sel)]
    · simp [v]
    · intro u _ hu
      have ne:c≠u.val:=fun eq=>hu (Subtype.ext eq.symm)
      simp [ne]
    · simp

/-- Direct coordinate decomposition into selected and complementary cells;
    exact count follows without any generic rank assumption. -/
noncomputable def receiverCoordEquiv (sel:E↪C):E⊕Unselected sel≃C := by
  classical
  refine Equiv.ofBijective (Sum.elim sel Subtype.val) ?_
  constructor
  · rintro (e|u) (f|v) he
    · exact congrArg Sum.inl (sel.injective he)
    · exact False.elim (v.property e he)
    · exact False.elim (u.property f he.symm)
    · exact congrArg Sum.inr (Subtype.ext he)
  · intro c
    by_cases h:∃e,sel e=c
    · obtain ⟨e,he⟩:=h; exact ⟨.inl e,he⟩
    · exact ⟨.inr ⟨c,fun e eq=>h ⟨e,eq⟩⟩,rfl⟩

#print axioms receiverSelect_mulVec
#print axioms receiverSelect_onto
#print axioms receiver_coordinate_kernel
#print axioms receiverCoordEquiv
end RectangularH3.FBOriginalV24
