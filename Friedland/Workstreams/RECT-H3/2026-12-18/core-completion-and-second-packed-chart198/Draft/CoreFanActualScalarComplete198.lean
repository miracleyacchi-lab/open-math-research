import CoreFanJointLift195
import CoreFanLiteralBasisLift196
import CoreFanCommonCompletion197
import CoreFanActualScalarKernel197

/-! The common scalar prescription, its spare maps, and the existing
base maps agree at the actual products simultaneously. The generic
prescription lemma is specialized to the literal physical row of each
base owner, not to a free map per scalar label. -/
namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators
open Matrix MvPolynomial

noncomputable def scalarGuardCell198 {p s k T : ℕ} (mark : Fin k ↪ Fin p)
    (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k)) :
    ReserveNonmark192 mark s → ScalarCoeffs192 ℂ p s k
  | .inl (j,l) => Pi.single (.inr j,l) 1
  | .inr x => Pi.single (baseCell192 mark x) 1 + Pi.single (addedCell192 mark extra x) 1

theorem coreFan_actual_scalar_complete198 {p s k T h B : ℕ} {Q : Type*}
    [Fintype Q] [DecidableEq Q] (mark : Fin k ↪ Fin p) (hT : k≤T)
    (cap : T*h≤B) (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (M : Fin p → Matrix Q (Fin B) ℂ) (core : Fin h ↪ Fin p)
    (onto : Function.Surjective
      (Matrix.mulVec (Matrix.of (fun j (v : Fin h × Fin B) => M (core v.1) j v.2))))
    (guard : MvPolynomial (ReserveNonmark192 mark s × Q) ℂ) (hg : guard ≠ 0) :
    ∃ lam : ℂ, lam ≠ 0 ∧
      ∃ y : ((ReserveNonmark192 mark s × Fin h) × Fin B) → ℂ,
      let v (q : ReserveNonmark192 mark s) (i : Fin h) := fun b => y ((q,i),b)
      let row (q : ReserveNonmark192 mark s) := (reserveAddress192 hT extra q).1
      ∃ spare : Fin s → (Fin B → ℂ) →ₗ[ℂ] (Q → ℂ),
      ∃ L : ScalarCoeffs192 ℂ p s k →ₗ[ℂ] (Q → ℂ),
      ∃ (J : Fin s → Type) (basis : (j : Fin s) → Module.Basis (J j) ℂ (Fin B → ℂ))
        (e : (j : Fin s) → {i : ReserveNonmark192 mark s × Fin h // row i.1=j} ↪ J j),
        let F := Sum.elim (fun i => (M i).mulVecLin) spare
        let A : (((Fin p ⊕ Fin s) × (Fin k ⊕ Fin B)) → ℂ) →ₗ[ℂ] (Q → ℂ) := fullCoreMap196 L F
        let value (q : ReserveNonmark192 mark s) :=
          ∑ i, ((baseScalarRow197 M q).mulVecLin+lam • (M (core i)).mulVecLin) (v q i)
        LinearIndependent ℂ (supportedPrivate195 (reservePrivate192 cap hT extra) y) ∧
        eval (fun q => value q.1 q.2) guard ≠ 0 ∧
        (∀ q, L (scalarGuardCell198 mark extra q) = value q) ∧
        (∀ j l, scalarCoreProduct196 (Pi.single (Sum.inr j) (1:ℂ)) (Pi.single l 1)
          (-∑ i,v (.inl (j,l)) i) ∈ LinearMap.ker A) ∧
        (∀ x : ReserveCell192 mark, scalarCoreProduct196
          ((Pi.single (Sum.inl x.val.1) (1:ℂ) : Fin p ⊕ Fin s → ℂ)+Pi.single (Sum.inr (extra x).1) (1:ℂ)) (Pi.single x.val.2 1)
          (-∑ i,v (.inr x) i) ∈ LinearMap.ker A) ∧
        (∀ l, scalarCoreProduct196 (Pi.single (Sum.inl (mark l)) (1:ℂ)) (Pi.single l 1)
          (0 : Fin B → ℂ) ∈ LinearMap.ker A) ∧
        (∀ q i, spare (row q) (v q i)=lam • (M (core i)).mulVecLin (v q i)) ∧
        (∀ j i, basis j (e j i) = (fun b => y (i.val,b))) ∧
        ∀ j t, t ∉ Set.range (e j) → spare j (basis j t)=0 := by
  classical
  obtain ⟨lam,hl,y,_S,L,hi,hg',_hslot,hs,hb,hm⟩ :=
    coreFan_actual_scalar_lifts195 mark hT cap extra (fun i => M (core i)) (baseScalarRow197 M) onto guard hg
  let want (q : ReserveNonmark192 mark s × Fin h) :=
    lam • (M (core q.2)).mulVecLin (fun b => y (q,b))
  obtain ⟨J,C,e,S,he,hS,hz⟩ := coreFan_common_completion197 mark hT cap extra y hi want
  have hslot (q : ReserveNonmark192 mark s) (i : Fin h) :
      S (reserveAddress192 hT extra q).1 (fun b => y ((q,i),b)) =
        lam • (M (core i)).mulVecLin (fun b => y ((q,i),b)) := hS (q,i)
  refine ⟨lam,hl,y,S,L,J,C,e,hi,hg',?_,?_,?_,?_,hslot,he,hz⟩
  · rintro (⟨j,l⟩ | x)
    · exact hs j l
    · exact hb x
  · intro j l
    apply coreFan_genuine_spare_scalar_lift196
    rw [hs j l]
    apply Finset.sum_congr rfl
    intro i _
    have ht := hslot (.inl (j,l)) i
    change S j (fun b => y ((Sum.inl (j,l),i),b)) =
      lam • (M (core i)).mulVecLin (fun b => y ((Sum.inl (j,l),i),b)) at ht
    simpa [baseScalarRow197] using ht.symm
  · intro x
    apply coreFan_genuine_shear_lift196
    rw [hb x]
    apply Finset.sum_congr rfl
    intro i _
    simp only [LinearMap.add_apply,LinearMap.smul_apply,Sum.elim_inl,Sum.elim_inr,baseScalarRow197]
    rw [show S (extra x).1 (fun b => y ((Sum.inr x,i),b)) =
      lam • (M (core i)).mulVecLin (fun b => y ((Sum.inr x,i),b)) from hslot (.inr x) i]
  · intro l
    apply fullCoreMap_fixed_mark196
    rw [product_single196,hm l]

#print axioms coreFan_actual_scalar_complete198
end RectangularH3.FortyEight.SmallWide
