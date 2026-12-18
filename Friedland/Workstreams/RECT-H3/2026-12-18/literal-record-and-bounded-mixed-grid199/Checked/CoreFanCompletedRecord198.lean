import CoreFanActualScalarComplete198
import CoreFanAssembleRecord197
import CoreFanMatrixOnto198

/-! Produce a full literal kernel record over an already constructed
physical base core. Dominance and the local core ranks are not assumed
proved by this assembly theorem. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial Module
open scoped BigOperators

theorem coreFan_completed_record198 {p s k T h B E : ℕ} {Q H : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype H]
    (mark : Fin k ↪ Fin p) (hT : k≤T)
    (cap : T*h≤B) (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (M : Fin p → Matrix Q (Fin B) ℂ) (core : Fin h ↪ Fin p)
    (onto : Function.Surjective
      (Matrix.mulVec (Matrix.of (fun j (v : Fin h × Fin B) => M (core v.1) j v.2))))
    (guard : MvPolynomial (ReserveNonmark192 mark s × Q) ℂ) (hg : guard ≠ 0)
    (old : H → CoreAmbient197 ℂ (Fin p ⊕ Fin s) (Fin k) (Fin B))
    (oldind : LinearIndependent ℂ old)
    (oldScalar : ∀ i r l, old i (r,.inl l)=0)
    (oldSpare : ∀ i j z, old i (.inr j,.inr z)=0)
    (oldKer : ∀ i, coreBlockMap196 (fun j => (M j).mulVecLin)
      (fun q : Fin p × Fin B => old i (.inl q.1,.inr q.2)) = 0)
    (hcount : Fintype.card H=p*B-E) (hQ : Fintype.card Q=E) (hE : E≤p*B) :
    ∃ (lam : ℂ) (y : ((ReserveNonmark192 mark s × Fin h) × Fin B) → ℂ)
      (S : Fin s → (Fin B → ℂ) →ₗ[ℂ] (Q → ℂ))
      (L : ScalarCoeffs192 ℂ p s k →ₗ[ℂ] (Q → ℂ))
      (J : Fin s → Type)
      (basis : (j : Fin s) → Basis (J j) ℂ (Fin B → ℂ))
      (fst : (j : Fin s) → J j → Fin p ⊕ Fin s → ℂ)
      (shift : ScalarCell192 p s k → Fin B → ℂ),
      let owner : Fin s ↪ Fin p ⊕ Fin s := ⟨Sum.inr,Sum.inr_injective⟩
      let scalar := scalarLift197 mark extra shift
      let spare := spareProduct197 (V:=Fin k) owner fst basis
      let products := Sum.elim scalar (Sum.elim spare old)
      let value (q : ReserveNonmark192 mark s) :=
        ∑ i, ((baseScalarRow197 M q).mulVecLin+lam • (M (core i)).mulVecLin) (fun b => y ((q,i),b))
      lam ≠ 0 ∧ eval (fun q => value q.1 q.2) guard ≠ 0 ∧
      (∀ q, L (scalarGuardCell198 mark extra q) = value q) ∧
      (∀ l, shift (.inl (mark l),l) = 0) ∧
      LinearIndependent ℂ products ∧ Submodule.span ℂ (Set.range products) =
        LinearMap.ker (fullCoreMap196 L (Sum.elim (fun i => (M i).mulVecLin) S)) := by
  classical
  obtain ⟨lam,hl,y,S,L,J,C,e,_,hg',_hL,hs,hb,hm,hslot,he,hz⟩ :=
    coreFan_actual_scalar_complete198 mark hT cap extra M core onto guard hg
  let addr (q : ReserveNonmark192 mark s × Fin h) := (reserveAddress192 hT extra q.1).1
  let I (j : Fin s) := {q : ReserveNonmark192 mark s × Fin h // addr q=j}
  let ownerCore (j : Fin s) (q : I j) := core q.val.2
  let fst := spareFirst197 e ownerCore lam
  let shift (q : ScalarCell192 p s k) : Fin B → ℂ :=
    match q.1 with
    | .inr j => -∑ i : Fin h, fun b => y ((.inl (j,q.2),i),b)
    | .inl j => if hj : j ≠ mark q.2 then
        -∑ i : Fin h, fun b => y ((.inr ⟨(j,q.2),hj⟩,i),b)
      else 0
  let F := Sum.elim (fun j => (M j).mulVecLin) S
  have hs' (q : ScalarCell192 p s k) :
      scalarLift197 mark extra shift q ∈ LinearMap.ker (fullCoreMap196 L F) := by
    rcases q with ⟨i | j,l⟩
    · by_cases hn : i ≠ mark l
      · simpa only [scalarLift197,scalarFirst197,shift,dif_pos hn] using
          hb (⟨(i,l),hn⟩ : ReserveCell192 mark)
      · have hv : i=mark l := not_ne_iff.mp hn
        subst i
        simpa only [scalarLift197,scalarFirst197,shift,dif_neg (not_not_intro rfl)] using hm l
    · exact hs j l
  have ht (j : Fin s) (q : I j) :
      S j (C j (e j q))=lam • (M (ownerCore j q)).mulVecLin (C j (e j q)) := by
    rw [he j q]
    have hh := hslot q.val.1 q.val.2
    change S (addr q.val) (fun b => y (q.val,b)) = _ at hh
    rw [q.property] at hh
    exact hh
  let localFinite (j : Fin s) : Finite (J j) := Module.Finite.finite_basis (C j)
  let localFintype (j : Fin s) : Fintype (J j) :=
    Fintype.ofFinite (J j)
  have hline := coreFan_spare_completed197 L (fun j => (M j).mulVecLin) S e ownerCore lam C ht hz
  have ho (i : H) : old i ∈ LinearMap.ker (fullCoreMap196 L F) := by
    change L (fun q => old i (q.1,.inl q.2)) +
      coreBlockMap196 F (fun q => old i (q.1,.inr q.2))=0
    have h0 : (fun q : ScalarCell192 p s k => old i (q.1,.inl q.2))=0 := by
      funext q
      exact oldScalar i _ _
    rw [h0,map_zero,zero_add,coreBlockMap_apply197,Fintype.sum_sum_type]
    have h1 (j : Fin s) : (fun z => old i (.inr j,.inr z))=0 := by
      funext z
      exact oldSpare i j z
    simp only [F,Sum.elim_inl,Sum.elim_inr,h1,map_zero,Finset.sum_const_zero,add_zero]
    simpa only [coreBlockMap_apply197] using oldKer i
  have hOnto := coreFan_extend_onto197 (fun j => (M j).mulVecLin) S core (coreFan_selected_rows_onto198 M core onto)
  obtain ⟨ind,eq⟩ := coreFan_assemble_record197 mark extra L (fun j => (M j).mulVecLin) S
    shift fst C old hOnto hcount hQ hE (spareFirst_project197 e ownerCore lam)
    oldind oldScalar oldSpare hs' hline.2 ho
  exact ⟨lam,y,S,L,J,C,fst,shift,hl,hg',_hL,(fun l => by simp [shift]),ind,eq⟩

#print axioms coreFan_completed_record198
end RectangularH3.FortyEight.SmallWide
