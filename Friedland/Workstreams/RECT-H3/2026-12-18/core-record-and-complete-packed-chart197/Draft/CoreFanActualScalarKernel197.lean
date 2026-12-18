import CoreFanJointLift195
import CoreFanLiteralBasisLift196

/-! The common scalar prescription, its spare maps, and the existing
base maps agree at the actual products simultaneously. The generic
prescription lemma is specialized to the literal physical row of each
base owner, not to a free map per scalar label. -/
namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators
open Matrix MvPolynomial

noncomputable def baseScalarRow197 {p s k B : ℕ} {Q : Type*}
    {mark : Fin k ↪ Fin p} (M : Fin p → Matrix Q (Fin B) ℂ) :
    ReserveNonmark192 mark s → Matrix Q (Fin B) ℂ
  | .inl _ => 0
  | .inr x => M x.val.1

theorem coreFan_actual_scalar_kernel197 {p s k T h B : ℕ} {Q : Type*}
    [Fintype Q] [DecidableEq Q] (mark : Fin k ↪ Fin p) (hT : k≤T)
    (cap : T*h≤B) (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (M : Fin p → Matrix Q (Fin B) ℂ) (core : Fin h ↪ Fin p)
    (onto : Function.Surjective
      (Matrix.mulVec (Matrix.of (fun j (v : Fin h × Fin B) => M (core v.1) j v.2))))
    (guard : MvPolynomial (ReserveNonmark192 mark s × Q) ℂ) (hg : guard ≠ 0) :
    ∃ lam : ℂ, lam ≠ 0 ∧
      ∃ y : ((ReserveNonmark192 mark s × Fin h) × Fin B) → ℂ,
      ∃ spare : Fin s → (Fin B → ℂ) →ₗ[ℂ] (Q → ℂ),
      ∃ L : ScalarCoeffs192 ℂ p s k →ₗ[ℂ] (Q → ℂ),
        let v (q : ReserveNonmark192 mark s) (i : Fin h) := fun b => y ((q,i),b)
        let row (q : ReserveNonmark192 mark s) := (reserveAddress192 hT extra q).1
        let F := Sum.elim (fun i => (M i).mulVecLin) spare
        let A := fullCoreMap196 L F
        let value (q : ReserveNonmark192 mark s) :=
          ∑ i, ((baseScalarRow197 M q).mulVecLin+lam • (M (core i)).mulVecLin) (v q i)
        LinearIndependent ℂ (supportedPrivate195 (reservePrivate192 cap hT extra) y) ∧
        eval (fun q => value q.1 q.2) guard ≠ 0 ∧
        (∀ j l, scalarCoreProduct196 (Pi.single (Sum.inr j) 1) (Pi.single l 1)
          (-∑ i,v (.inl (j,l)) i) ∈ LinearMap.ker A) ∧
        (∀ x : ReserveCell192 mark, scalarCoreProduct196
          (Pi.single (Sum.inl x.val.1) 1+Pi.single (Sum.inr (extra x).1) 1) (Pi.single x.val.2 1)
          (-∑ i,v (.inr x) i) ∈ LinearMap.ker A) ∧
        (∀ l, scalarCoreProduct196 (Pi.single (Sum.inl (mark l)) 1) (Pi.single l 1)
          (0 : Fin B → ℂ) ∈ LinearMap.ker A) ∧
        ∀ q i, scalarCoreProduct196
          (Pi.single (Sum.inr (row q)) 1-lam • Pi.single (Sum.inl (core i)) 1)
          (0 : Fin k → ℂ) (v q i) ∈ LinearMap.ker A := by
  classical
  obtain ⟨lam,hl,y,S,L,hi,hg',hslot,hs,hb,hm⟩ :=
    coreFan_actual_scalar_lifts195 mark hT cap extra (fun i => M (core i)) (baseScalarRow197 M) onto guard hg
  refine ⟨lam,hl,y,S,L,hi,hg',?_,?_,?_,?_⟩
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
  · intro q i
    apply fullCoreMap_spare_product196
    exact hslot q i

#print axioms coreFan_actual_scalar_kernel197
end RectangularH3.FortyEight.SmallWide
