import CoreFanReserveFrame301
import CoreFanCompletedRecord198
import CoreFanLiteralRecord199
namespace RectangularH3.FortyEight.SmallWide
open Matrix Module
noncomputable section
variable {p s k B h T : ℕ} {Q : Type*}
variable (mark : Fin k ↪ Fin p) (cap : T*h≤B) (ht : k≤T)
 (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
variable (v : Slot301 mark (h:=h) → Fin B → ℂ)
def reserveBasis308 (r : Fin s) (hr : (reserveFrame301 mark cap ht extra v r).det ≠ 0) :
    Basis (Fin B) ℂ (Fin B → ℂ) := by
  let C := reserveFrame301 mark cap ht extra v r
  have hu : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr hr)
  exact (Pi.basisFun ℂ _).map (LinearEquiv.ofBijective C.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu,Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩)
theorem reserveBasis_col308 (r : Fin s) (hr : (reserveFrame301 mark cap ht extra v r).det ≠ 0)
    (b : Fin B) : reserveBasis308 mark cap ht extra v r hr b =
      (reserveFrame301 mark cap ht extra v r).col b := by
  rw [reserveBasis308,Basis.map_apply,Pi.basisFun_apply]
  change (reserveFrame301 mark cap ht extra v r).mulVec (Pi.single b 1) = _
  exact Matrix.mulVec_single_one _ _
def reserveEmbedding308 (r : Fin s) :
    {q : Slot301 mark (h:=h) // (reservePrivate192 cap ht extra q).1 = r} ↪ Fin B where
  toFun q := (reservePrivate192 cap ht extra q.val).2
  inj' q q' H := Subtype.ext ((reservePrivate192 cap ht extra).injective
    (Prod.ext (q.property.trans q'.property.symm) H))
theorem reserveBasis_slot308 (r : Fin s) (hr : (reserveFrame301 mark cap ht extra v r).det ≠ 0)
    (q : {q : Slot301 mark (h:=h) // (reservePrivate192 cap ht extra q).1 = r}) :
    reserveBasis308 mark cap ht extra v r hr (reserveEmbedding308 mark cap ht extra r q) = v q.val := by
  classical
  rw [reserveBasis_col308]
  funext a
  let b := (reservePrivate192 cap ht extra q.val).2
  have he : reservePrivate192 cap ht extra q.val = (r,b) := Prod.ext q.property rfl
  have H : ∃ x, reservePrivate192 cap ht extra x = (r,b) := ⟨q.val,he⟩
  have E : Classical.choose H = q.val := (reservePrivate192 cap ht extra).injective
    ((Classical.choose_spec H).trans he.symm)
  change reserveFrame301 mark cap ht extra v r a b = _
  rw [reserveFrame301,dif_pos H,E]
theorem reserveBasis_zero308 (r : Fin s) (hr : (reserveFrame301 mark cap ht extra v r).det ≠ 0)
    (F : Fin h → Matrix Q (Fin B) ℂ) (l : ℂ) (b : Fin B)
    (hb : b ∉ Set.range (reserveEmbedding308 mark cap ht extra r)) :
    (reserveMatrix301 mark cap ht extra v F l r).mulVecLin
      (reserveBasis308 mark cap ht extra v r hr b) = 0 := by
  classical
  have H : ¬ ∃ x, reservePrivate192 cap ht extra x = (r,b) := by
    rintro ⟨q,hq⟩
    exact hb ⟨⟨q,congrArg Prod.fst hq⟩,congrArg Prod.snd hq⟩
  rw [reserveBasis_col308]
  funext d
  have E := congrFun (congrFun (reserveMatrix_frame301 mark cap ht extra v F l r hr) d) b
  have HZ : reserveTarget301 mark cap ht extra v F l r d b = 0 := by
    unfold reserveTarget301
    rw [dif_neg H]
  simpa only [Matrix.mul_apply,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.col_apply,
    Pi.zero_apply,HZ] using E

open MvPolynomial
set_option maxHeartbeats 850000 in
theorem reserve_completed_explicit309 {p s k T h B E : ℕ} {Q H : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype H]
    (mark : Fin k ↪ Fin p) (hT : k≤T)
    (cap : T*h≤B) (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (M : Fin p → Matrix Q (Fin B) ℂ) (core : Fin h ↪ Fin p)
    (onto : Function.Surjective
      (Matrix.mulVec (Matrix.of (fun j (v : Fin h × Fin B) => M (core v.1) j v.2))))
    (lam : ℂ)
    (y : ((ReserveNonmark192 mark s × Fin h) × Fin B) → ℂ)
    (hr : ∀ j, (reserveFrame301 mark cap hT extra (fun q b => y (q,b)) j).det ≠ 0)
    (old : H → CoreAmbient197 ℂ (Fin p ⊕ Fin s) (Fin k) (Fin B))
    (oldind : LinearIndependent ℂ old)
    (oldScalar : ∀ i r l, old i (r,.inl l)=0)
    (oldSpare : ∀ i j z, old i (.inr j,.inr z)=0)
    (oldKer : ∀ i, coreBlockMap196 (fun j => (M j).mulVecLin)
      (fun q : Fin p × Fin B => old i (.inl q.1,.inr q.2)) = 0)
    (hcount : Fintype.card H=p*B-E) (hQ : Fintype.card Q=E) (hE : E≤p*B) :
    ∃ (S : Fin s → (Fin B → ℂ) →ₗ[ℂ] (Q → ℂ))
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
      
      S = (fun j => (reserveMatrix301 mark cap hT extra (fun q b => y (q,b)) (fun i => M (core i)) lam j).mulVecLin) ∧
      (∀ q, L (scalarGuardCell198 mark extra q) = value q) ∧
      (∀ l, shift (.inl (mark l),l) = 0) ∧
      LinearIndependent ℂ products ∧ Submodule.span ℂ (Set.range products) =
        LinearMap.ker (fullCoreMap196 L (Sum.elim (fun i => (M i).mulVecLin) S)) := by
  classical
  let v (q : ReserveNonmark192 mark s × Fin h) := fun b => y (q,b)
  let S (j : Fin s) := (reserveMatrix301 mark cap hT extra v (fun i => M (core i)) lam j).mulVecLin
  let C (j : Fin s) := reserveBasis308 mark cap hT extra v j (hr j)
  let e (j : Fin s) := reserveEmbedding308 (h:=h) mark cap hT extra j
  let I (j : Fin s) := {q : ReserveNonmark192 mark s × Fin h // (reservePrivate192 cap hT extra q).1=j}
  let ownerCore (j : Fin s) (q : I j) := core q.val.2
  let value (q : ReserveNonmark192 mark s) :=
    ∑ i, ((baseScalarRow197 M q).mulVecLin+lam • (M (core i)).mulVecLin) (v (q,i))
  let values (q : ScalarCell192 p s k) :=
    match q.1 with
    | .inr j => value (.inl (j,q.2))
    | .inl j => if hn : j ≠ mark q.2 then value (.inr ⟨(j,q.2),hn⟩) else 0
  let L : ScalarCoeffs192 ℂ p s k →ₗ[ℂ] (Q → ℂ) :=
    (scalarReserveBasis192 ℂ mark extra).constr ℂ values
  have _hL (q) : L (scalarGuardCell198 mark extra q) = value q := by
    rcases q with ⟨j,l⟩ | x
    · rw [scalarGuardCell198, ← scalarReserveBasis_spare192 ℂ mark extra]
      exact Basis.constr_basis (scalarReserveBasis192 ℂ mark extra) ℂ values _
    · rw [scalarGuardCell198, ← scalarReserveBasis_nonmark192 ℂ mark extra]
      rw [show L = _ from rfl, Basis.constr_basis]
      simp [values,baseCell192,x.property]
  have hm (l : Fin k) : L (Pi.single (.inl (mark l),l) 1) = 0 := by
    rw [← scalarReserveBasis_mark192 ℂ mark extra]
    rw [show L = _ from rfl, Basis.constr_basis]
    simp [values]
  have hslot (q : ReserveNonmark192 mark s) (i : Fin h) :
      S (reserveAddress192 hT extra q).1 (v (q,i)) =
        lam • (M (core i)).mulVecLin (v (q,i)) :=
    reserveMatrix_slot301 mark cap hT extra v (fun i => M (core i)) lam (q,i) (hr _)
  have hs (j : Fin s) (l : Fin k) :
      scalarCoreProduct196 (Pi.single (Sum.inr j) 1 : Fin p ⊕ Fin s → ℂ) (Pi.single l 1 : Fin k → ℂ)
      (-∑ i,v (.inl (j,l),i)) ∈ LinearMap.ker (fullCoreMap196 L (Sum.elim (fun i => (M i).mulVecLin) S)) := by
    apply coreFan_genuine_spare_scalar_lift196
    have hh := _hL (.inl (j,l))
    change L (Pi.single (.inr j,l) 1) = value (.inl (j,l)) at hh
    rw [hh]
    apply Finset.sum_congr rfl
    intro i _
    have ht' := hslot (.inl (j,l)) i
    change S j (v (.inl (j,l),i)) = lam • (M (core i)).mulVecLin (v (.inl (j,l),i)) at ht'
    simpa [value,baseScalarRow197] using ht'.symm
  have hb (x : ReserveCell192 mark) :
      scalarCoreProduct196
        ((Pi.single (Sum.inl x.val.1) (1:ℂ) : Fin p ⊕ Fin s → ℂ)+Pi.single (Sum.inr (extra x).1) 1)
        (Pi.single x.val.2 1) (-∑ i,v (.inr x,i)) ∈
      LinearMap.ker (fullCoreMap196 L (Sum.elim (fun i => (M i).mulVecLin) S)) := by
    apply coreFan_genuine_shear_lift196
    have hh := _hL (.inr x)
    change L (Pi.single (baseCell192 mark x) 1 + Pi.single (addedCell192 mark extra x) 1) = value (.inr x) at hh
    rw [hh]
    apply Finset.sum_congr rfl
    intro i _
    simp only [LinearMap.add_apply,LinearMap.smul_apply,Sum.elim_inl,Sum.elim_inr,baseScalarRow197]
    rw [show S (extra x).1 (v (.inr x,i)) = lam • (M (core i)).mulVecLin (v (.inr x,i)) from hslot (.inr x) i]
  have hm' (l : Fin k) :
      scalarCoreProduct196 (Pi.single (Sum.inl (mark l)) 1 : Fin p ⊕ Fin s → ℂ) (Pi.single l 1 : Fin k → ℂ) (0 : Fin B → ℂ) ∈
      LinearMap.ker (fullCoreMap196 L (Sum.elim (fun i => (M i).mulVecLin) S)) := by
    apply fullCoreMap_fixed_mark196
    rw [product_single196,hm l]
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
        simpa only [scalarLift197,scalarFirst197,shift,dif_neg (not_not_intro rfl)] using hm' l
    · exact hs j l
  have ht (j : Fin s) (q : I j) :
      S j (C j (e j q))=lam • (M (ownerCore j q)).mulVecLin (C j (e j q)) := by
    rw [reserveBasis_slot308 mark cap hT extra v j (hr j) q]
    have hh := hslot q.val.1 q.val.2
    change S (reservePrivate192 cap hT extra q.val).1 (v q.val) = _ at hh
    rw [q.property] at hh
    exact hh
  have hz (j : Fin s) (b : Fin B) (hb : b ∉ Set.range (e j)) : S j (C j b)=0 :=
    reserveBasis_zero308 mark cap hT extra v j (hr j) (fun i => M (core i)) lam b hb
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
  exact ⟨S,L,(fun _ => Fin B),C,fst,shift,rfl,_hL,(fun l => by simp [shift]),ind,eq⟩


theorem reserve_literal_explicit310 {p s k T h B E : ℕ} {Q : Type*} {H : Type}
    [Fintype Q] [DecidableEq Q] [Fintype H]
    (mark : Fin k ↪ Fin p) (hT : k≤T)
    (cap : T*h≤B) (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (M : Fin p → Matrix Q (Fin B) ℂ) (core : Fin h ↪ Fin p)
    (onto : Function.Surjective
      (Matrix.mulVec (Matrix.of (fun j (v : Fin h × Fin B) => M (core v.1) j v.2))))
    (lam : ℂ) (y : ((ReserveNonmark192 mark s × Fin h) × Fin B) → ℂ)
    (hr : ∀ j, (reserveFrame301 mark cap hT extra (fun q b => y (q,b)) j).det ≠ 0)
    (oldX : H → Fin p → ℂ) (oldY : H → Fin B → ℂ)
    (oldind : LinearIndependent ℂ (fun i => productVector196 (oldX i) (oldY i)))
    (oldKer : ∀ i, coreBlockMap196 (fun j => (M j).mulVecLin)
      (productVector196 (oldX i) (oldY i)) = 0)
    (hcount : Fintype.card H=p*B-E) (hQ : Fintype.card Q=E) (hE : E≤p*B) :
    ∃ (S : Fin s → (Fin B → ℂ) →ₗ[ℂ] (Q → ℂ))
      (L : ScalarCoeffs192 ℂ p s k →ₗ[ℂ] (Q → ℂ))
      (J : Type) (_ : Fintype J)
      (X : J → Fin p ⊕ Fin s → ℂ) (Y : J → Fin k ⊕ Fin B → ℂ),
      let A := fullCoreMap196 L (Sum.elim (fun j => (M j).mulVecLin) S)
      let v := fun i => productVector196 (X i) (Y i)
      S = (fun j => (reserveMatrix301 mark cap hT extra (fun q b => y (q,b))
        (fun i => M (core i)) lam j).mulVecLin) ∧
      (∀ q, L (scalarGuardCell198 mark extra q) =
        ∑ i, ((baseScalarRow197 M q).mulVecLin+lam • (M (core i)).mulVecLin) (fun b => y ((q,i),b))) ∧
      (∀ l, ∃ j, X j = Pi.single (.inl (mark l)) 1 ∧
        Y j = Sum.elim (Pi.single l 1) 0) ∧
      LinearIndependent ℂ v ∧ Submodule.span ℂ (Set.range v) = LinearMap.ker A := by
  classical
  let v0 := fun i => productVector196 (oldX i) (oldY i)
  let old := fun i => oldCoreExtend198 (S:=Fin s) (V:=Fin k) (v0 i)
  obtain ⟨hoi,hos,hop,hok⟩ := oldCoreExtend_record198 (S:=Fin s) (V:=Fin k)
    (fun j => (M j).mulVecLin) v0 oldind oldKer
  obtain ⟨S,L,J,C,fst,shift,hS,hL,hshift,hi,he⟩ :=
    reserve_completed_explicit309 mark hT cap extra M core onto lam y hr
      old hoi hos hop hok hcount hQ hE
  let localFinite (j : Fin s) : Finite (J j) := Module.Finite.finite_basis (C j)
  let localFintype (j : Fin s) : Fintype (J j) := Fintype.ofFinite (J j)
  let I := ScalarCell192 p s k ⊕ ((Σ j, J j) ⊕ H)
  let X : I → Fin p ⊕ Fin s → ℂ := Sum.elim (scalarFirst197 mark extra)
    (Sum.elim (fun j => fst j.1 j.2) (fun i => Sum.elim (oldX i) (fun _ => 0)))
  let Y : I → Fin k ⊕ Fin B → ℂ := Sum.elim (fun q => Sum.elim (Pi.single q.2 1) (shift q))
    (Sum.elim (fun j => Sum.elim 0 (C j.1 j.2)) (fun i => Sum.elim 0 (oldY i)))
  let owner : Fin s ↪ Fin p ⊕ Fin s := ⟨Sum.inr,Sum.inr_injective⟩
  have hv : (fun i => productVector196 (X i) (Y i)) =
      Sum.elim (scalarLift197 mark extra shift)
        (Sum.elim (spareProduct197 (V:=Fin k) owner fst C) old) := by
    funext i
    rcases i with i | j | h
    · rfl
    · rfl
    · exact (oldCoreExtend_product198 (oldX h) (oldY h)).symm
  refine ⟨S,L,I,inferInstance,X,Y,hS,hL,?_,?_,?_⟩
  · intro l
    refine ⟨(Sum.inl (Sum.inl (mark l),l) : I),?_,?_⟩
    · simp [X,scalarFirst197]
    · simp [Y,hshift]
  · rw [hv]
    exact hi
  · rw [hv]
    exact he


#print axioms reserve_literal_explicit310
#print axioms reserve_completed_explicit309
end
end RectangularH3.FortyEight.SmallWide
