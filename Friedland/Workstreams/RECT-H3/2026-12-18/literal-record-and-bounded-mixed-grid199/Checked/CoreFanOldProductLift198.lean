import CoreFanBaseOnto197

/-! Embed the *old* core kernel products into the larger physical
coordinate space, preserving each rank-one factor and its entire
linear independence, not just the old kernel dimension. -/
namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators

variable {K P S V Z Q H : Type*} [Field K] [Fintype P]
  [AddCommGroup Q] [Module K Q]

def oldCoreExtend198 (v : P × Z → K) : CoreAmbient197 K (P ⊕ S) V Z
  | (.inl i,.inr j) => v (i,j)
  | _ => 0

def oldCoreExtendLin198 : (P × Z → K) →ₗ[K] CoreAmbient197 K (P ⊕ S) V Z where
  toFun := oldCoreExtend198
  map_add' v w := by
    funext q
    rcases q with ⟨i | j,l | z⟩ <;> simp [oldCoreExtend198]
  map_smul' r v := by
    funext q
    rcases q with ⟨i | j,l | z⟩ <;> simp [oldCoreExtend198]

omit [Fintype P] in
theorem oldCoreExtend_injective198 :
    Function.Injective (oldCoreExtendLin198 (K:=K) (P:=P) (S:=S) (V:=V) (Z:=Z)) := by
  intro v w h
  funext q
  exact congrFun h (.inl q.1,.inr q.2)

omit [Fintype P] in
theorem oldCoreExtend_product198 (x : P → K) (z : Z → K) :
    oldCoreExtend198 (S:=S) (V:=V) (productVector196 x z) =
      scalarCoreProduct196 (Sum.elim x (fun _ => 0)) (0 : V → K) z := by
  funext q
  rcases q with ⟨i | j,l | k⟩ <;> simp [oldCoreExtend198,scalarCoreProduct196,productVector196]

theorem oldCoreExtend_record198 (F : P → (Z → K) →ₗ[K] Q)
    (v : H → P × Z → K)
    (hv : LinearIndependent K v) (hKer : ∀ i, coreBlockMap196 F (v i)=0) :
    let old := fun i => oldCoreExtend198 (S:=S) (V:=V) (v i)
    LinearIndependent K old ∧
      (∀ i r l, old i (r,.inl l)=0) ∧
      (∀ i j z, old i (.inr j,.inr z)=0) ∧
      ∀ i, coreBlockMap196 F (fun q => old i (.inl q.1,.inr q.2))=0 := by
  refine ⟨hv.map' _ (LinearMap.ker_eq_bot.mpr oldCoreExtend_injective198),?_,?_,hKer⟩
  · rintro i (r | j) l <;> simp [oldCoreExtend198]
  · intros
    rfl

#print axioms oldCoreExtend_record198
end RectangularH3.FortyEight.SmallWide
