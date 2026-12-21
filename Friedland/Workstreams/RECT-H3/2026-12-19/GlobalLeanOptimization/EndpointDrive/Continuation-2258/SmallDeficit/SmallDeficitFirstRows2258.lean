import NormalSum

namespace RectangularH3.SmallDeficit

section
variable {K Y U I : Type*} [Field K] [AddCommGroup Y] [Module K Y]
variable [AddCommGroup U] [Module K U]
variable {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- V18 §7.19: the first H-1 rows map to independent target blocks and
the last marked row maps to their product and the transverse block. -/
def firstRows2258 (F : ∀ i, Y ≃ₗ[K] V i) (H : Y →ₗ[K] (∀ i, V i) × U)
    : ((I → Y) × Y) →ₗ[K] (∀ i, V i) × U where
  toFun w := (fun i => F i (w.1 i) + (H w.2).1 i, (H w.2).2)
  map_add' u v := by
    ext i
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
      ac_rfl
    · simp only [Prod.snd_add,map_add]
  map_smul' t u := by
    ext i
    · change F i (t • u.1 i) + (H (t • u.2)).1 i = t • (F i (u.1 i) + (H u.2).1 i)
      rw [map_smul, map_smul, smul_add]
      rfl
    · change (H (t • u.2)).2 = (t • H u.2).2
      exact congrArg (fun p : (∀ i, V i) × U => p.2) (H.map_smul t u.2)

/-- Row tensor (-1,...,-1,1) with the listed second factor. -/
def firstRowsPure2258 (v : Y) : (I → Y) × Y := (fun _ => -v, v)

theorem first_rows_surjective2258 (F : ∀ i, Y ≃ₗ[K] V i)
    (H : Y →ₗ[K] (∀ i, V i) × U)
    (hπ : Function.Surjective (fun y => (H y).2)) :
    Function.Surjective (firstRows2258 F H) := by
  intro z
  obtain ⟨v,hv⟩ := hπ z.2
  refine ⟨(fun i => (F i).symm (z.1 i - (H v).1 i), v), Prod.ext ?_ hv⟩
  funext i
  change F i ((F i).symm (z.1 i - (H v).1 i)) + (H v).1 i = z.1 i
  rw [LinearEquiv.apply_symm_apply, sub_add_cancel]

theorem first_rows_kernel_pure2258 (F : ∀ i, Y ≃ₗ[K] V i)
    (H : Y →ₗ[K] (∀ i, V i) × U)
    (hcompat : ∀ v, (H v).2 = 0 → ∀ i, (H v).1 i = F i v)
    (w : (I → Y) × Y) :
    firstRows2258 F H w = 0 ↔ ∃ v : Y, (H v).2 = 0 ∧ w = firstRowsPure2258 v := by
  constructor
  · intro hw
    have hπ : (H w.2).2 = 0 := congrArg Prod.snd hw
    refine ⟨w.2,hπ, Prod.ext ?_ rfl⟩
    funext i
    apply (F i).injective
    change F i (w.1 i) = F i (-w.2)
    have hi : F i (w.1 i) + (H w.2).1 i = 0 := congrFun (congrArg Prod.fst hw) i
    rw [hcompat w.2 hπ i] at hi
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left hi
  · rintro ⟨v,hπ,rfl⟩
    apply Prod.ext
    · funext i
      change F i (-v) + (H v).1 i = 0
      rw [hcompat v hπ i,map_neg,neg_add_cancel]
    · exact hπ
end

#print axioms first_rows_surjective2258
#print axioms first_rows_kernel_pure2258
end RectangularH3.SmallDeficit
