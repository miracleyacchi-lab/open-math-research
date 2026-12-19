import CoreFanHigherPinnedReadback569
import CoreFanHigherActualJoint377Canonical
import CoreFanHigherIntrinsicReader434
import ContactOpen

/-! Density of the *fixed* higher ambient chart, at the exact critical
dimensions and with faithful intrinsic scalar+graph coordinates. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial RectangularH3.Contact
noncomputable section

theorem higher_pinned_intrinsic570Canonical [IsAlgClosed ℂ] {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q : ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉)
    (hh : (deficit a b c + (b-(q+2))-1)/(b-(q+2))=q+1) :
    let B := b-(q+2)
    let E := deficit a b c
    let p := 2*q+1
    let s := a-p
    let k := q+2
    let r := expected a b c
    ∃ d, d+1=B ∧ ∃ mark : Fin k ↪ Fin p,
      ∃ hqPos : 0<q, mark = higherMark369 hqPos (higherCanonicalRows355 q) (higherMarkedIndex377 q) ∧
      ∀ (sel : Fin k ↪ Fin r) (b₀ : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
        (F : FanPrivate344 (HigherMarked365 q) (Fin E) (Fin (d+1)))
        (P : HigherMarked365 q → Matrix (Fin (d+1)) (Fin E) ℂ),
        (∀ j, P j*F j=1) →
      ∀ {κ : Type} (I : range (fanPrivateProject344 F P) ≃ₗ[ℂ] (κ→ℂ))
        (guard : MvPolynomial (ScalarGuardIndex199 mark s (Fin E) ⊕ κ) ℂ), guard≠0 →
        ∃ z : HigherAmbientVar412 (HigherLiteralMarks416 (Fin r) (HigherFirst432 p s) (HigherSecond432 k d)) (Fin r) (Fin E)→ℂ,
          let A := (higherAmbientPoly412 (higherLiteralProductPoly416 b₀)).map (eval z)
          let M := fanQuotientTail348 A⁻¹
          let priv : FanPrivate344 (HigherMarked365 q) (Fin E) (Fin (d+1)) :=
            fun i j l => M j (b₀.symm (.inl (higherCanonicalRows355 q (higherMarkedRow365 i)),.inr l))
          let scal : ScalarGuardIndex199 mark s (Fin E) → ℂ :=
            fun i => M i.2 (b₀.symm ((higherScalarCell432 mark i.1).1,.inl (higherScalarCell432 mark i.1).2))
          (∀ l i, z (.inl (.inl (sel l,i)))=(if i=.inl (mark l) then 1 else 0)) ∧
          (∀ l j, z (.inl (.inr (sel l,j)))=(if j=.inl l then 1 else 0)) ∧
          A.det≠0 ∧ (∀ j, (P j * priv j).det≠0) ∧
            eval (Sum.elim scal (I (higherPhysicalGraph431 F priv P))) guard≠0 := by
  classical
  obtain ⟨d,hd,mark,hqPos,hMark,hRecord⟩ := higher_actual_joint377Canonical s ha ha' hb hc he hq hh
  refine ⟨d,hd,mark,hqPos,hMark,fun sel b₀ F P hP κ I guard hg => ?_⟩
  obtain ⟨w,hw⟩ := (show Generic (fun u => eval u guard≠0) from ⟨guard,hg,fun _ hx => hx⟩).nonempty
  let g := I.symm (w ∘ Sum.inr)
  let reader := higherIntrinsicReader434 F P I
  let lifted := higherIntrinsicGuard379 reader guard
  have heval : eval (Sum.elim (w ∘ Sum.inl) (fun ij => g.val ij.1 ij.2.1 ij.2.2)) lifted≠0 := by
    rw [show lifted = _ from rfl,higherIntrinsicGuard_eval379]
    have hv := higherIntrinsicReader_exact434 F P I hP g
    change eval (Sum.elim (w ∘ Sum.inl) (reader _)) guard ≠ 0
    rw [show reader _ = I g from hv,show I g = w ∘ Sum.inr from I.apply_symm_apply _]
    have hS : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr)=w := by funext j; cases j <;> rfl
    rw [hS]
    exact hw
  obtain ⟨x,y,hR,hgv⟩ := hRecord F P g.val hP (higherIntrinsicShift431 F P hP g) lifted (w ∘ Sum.inl) heval
  obtain ⟨vx,vy,z,hZ,hd',hPin,hp,hx,hy⟩ :=
    higher_pinned_realized_readback569 (higherCanonicalRows355 q)
      (higherCanonicalPrefix355 q) mark sel F P b₀ x y hR
  refine ⟨z,?_,?_,hd',hp,?_⟩
  · intro l i
    have h := (congrFun hZ (.inl (sel l,i))).trans (congrFun (hPin l).1 i)
    simpa [Pi.single_apply] using h
  · intro l i
    have h := (congrFun hZ (.inr (sel l,i))).trans (congrFun (hPin l).2 i)
    cases i <;> simpa [Pi.single_apply] using h
  rw [show lifted = _ from rfl,higherIntrinsicGuard_eval379] at hgv
  rw [hy,higherIntrinsicReader_exact434 F P I hP] at hgv
  let A := (higherAmbientPoly412 (higherLiteralProductPoly416 b₀)).map (eval z)
  let M := fanQuotientTail348 A⁻¹
  let scal : ScalarGuardIndex199 mark (a-(2*q+1)) (Fin (deficit a b c)) → ℂ :=
    fun i => M i.2 (b₀.symm ((higherScalarCell432 mark i.1).1,.inl (higherScalarCell432 mark i.1).2))
  have hs : scal=x := funext fun i => (hx i).symm
  change eval (Sum.elim scal _) guard≠0
  rw [hs]
  exact hgv

#print axioms higher_pinned_intrinsic570Canonical
end
end RectangularH3.FortyEight.SmallWide
