import CoreFanCompleteSlots197
import CoreFanReserveSlots192

/-! Join rowwise zero completions while retaining *one* private slot
assignment. The embeddings are over the literal row fibers. -/
namespace RectangularH3.FortyEight.SmallWide
open Module

theorem coreFan_common_completion197 {p s k T h B : ℕ} {Q : Type*}
    [AddCommGroup Q] [Module ℂ Q]
    (mark : Fin k ↪ Fin p) (hT : k≤T) (cap : T*h≤B)
    (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (y : ((ReserveNonmark192 mark s × Fin h) × Fin B) → ℂ)
    (hi : LinearIndependent ℂ (supportedPrivate195 (reservePrivate192 cap hT extra) y))
    (want : ReserveNonmark192 mark s × Fin h → Q) :
    let row (i : ReserveNonmark192 mark s × Fin h) :=
      (reserveAddress192 hT extra i.1).1
    ∃ (J : Fin s → Type) (C : (j : Fin s) → Basis (J j) ℂ (Fin B → ℂ))
      (e : (j : Fin s) → {i // row i=j} ↪ J j)
      (F : Fin s → (Fin B → ℂ) →ₗ[ℂ] Q),
        (∀ j i, C j (e j i) = (fun b => y (i.val,b))) ∧
        (∀ i, F (row i) (fun b => y (i,b))=want i) ∧
        ∀ j t, t ∉ Set.range (e j) → F j (C j t)=0 := by
  classical
  dsimp only
  let A := reservePrivate192 cap hT extra
  have H (s : Fin s) := spareMaps_complete_zero197 A y hi want s
  choose J C e F he hf hz using H
  refine ⟨J,C,e,F,he,?_,hz⟩
  intro i
  exact hf (A i).1 ⟨i,rfl⟩

#print axioms coreFan_common_completion197
end RectangularH3.FortyEight.SmallWide
