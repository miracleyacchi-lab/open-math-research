import X2NativeKernelFrame0203
import X2NativeRadoConsume0245
namespace RectangularH3.X2
open RectangularH3.X1 Module LinearMap Submodule
variable {K G I J I₀ : Type*} [Field K]
variable {B Q T W WP WC : G→Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
/-- Exact original all-basic span of one owner. The basic lift range
under the physical receiver quotient equals the span of the literal
projected labels, so the marked-j same-Ug dimensional witness can be
used without asking for a stronger all-space saturation. -/
theorem x2_exceptional_basic_image_read0450
    (R : X2RawReceiver0134 K G I J B Q T W WP WC) (j : G)
    (Jj : (Site0203 B Q T j→K)→ₗ[K](I→K))
    (hY : ∀ l,(R.donor j).y l=Jj (Pi.basisFun K (Site0203 B Q T j) l))
    (s : Finset (rawBasic0134 (B:=B)))
    (hs : ∀ l∈s,l.1=j)
    (hAll : ∀ l : B j,(⟨j,l⟩ : rawBasic0134 (B:=B))∈s) :
    let lift := nativeBasicLift0203 (K:=K) (B:=B j) (E:=Q j⊕T j)
    span K (Set.range (fun l : s=>R.freeBasicY l)) = lift.range.map Jj := by
  classical
  intro lift
  have hLift (l : B j) : lift (Pi.basisFun K (B j) l)=Pi.basisFun K (Site0203 B Q T j) (.inl l) := by
    funext x
    cases x with
    | inl x => simp [lift,nativeBasicLift0203,Pi.basisFun_apply,Pi.single_apply]
    | inr x => simp [lift,nativeBasicLift0203,Pi.basisFun_apply]
  have hEq : Set.range (fun l : s=>R.freeBasicY l) =
      Set.range (fun l : B j=>Jj (lift (Pi.basisFun K (B j) l))) := by
    ext x
    constructor
    · rintro ⟨l,rfl⟩
      rcases l with ⟨⟨u,l⟩,hl⟩
      have he : u=j := hs _ hl
      subst u
      refine ⟨l,?_⟩
      change Jj (lift (Pi.basisFun K (B j) l))=(R.donor j).y (.inl l)
      rw [hLift,hY]
    · rintro ⟨l,rfl⟩
      refine ⟨⟨⟨j,l⟩,hAll l⟩,?_⟩
      change (R.donor j).y (.inl l)=Jj (lift (Pi.basisFun K (B j) l))
      rw [hY,hLift]
  rw [hEq]
  change span K (Set.range ((Jj.comp lift) ∘ (Pi.basisFun K (B j) : B j→B j→K)))=_
  rw [Set.range_comp,←Submodule.map_span,(Pi.basisFun K (B j)).span_eq,Submodule.map_top,
    LinearMap.range_comp]
#print axioms x2_exceptional_basic_image_read0450
end RectangularH3.X2
