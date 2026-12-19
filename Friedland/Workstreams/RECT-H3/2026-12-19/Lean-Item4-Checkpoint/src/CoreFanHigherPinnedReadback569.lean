import CoreFanHigherRealizedReadback432

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap
noncomputable section

theorem higher_pinned_realized_readback569 {m d p s E r : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (e : HigherUpperRows354 m ≃ Fin p) (u : Fin (m+1) ≃ Option (Fin m))
    (mark : Fin (m+2) ↪ Fin p) (sel : Fin (m+2) ↪ Fin r)
    (F : FanPrivate344 (HigherMarked365 m) Q (Fin (d+1)))
    (P : HigherMarked365 m → Matrix (Fin (d+1)) Q ℂ)
    (b : Fin r ⊕ Q ≃ HigherFirst432 p s × HigherSecond432 (m+2) d)
    (x : ScalarGuardIndex199 mark s Q → ℂ) (y : HigherJointIndex365 m d Q → ℂ)
    (hR : coreFanRealizes199 mark (higherReserveGraph369 (E:=E) e u (fun j => 1-F j*P j) P) x y) :
    ∃ (vx : Fin r→HigherFirst432 p s→ℂ) (vy : Fin r→HigherSecond432 (m+2) d→ℂ)
      (z : HigherAmbientVar412 (HigherLiteralMarks416 (Fin r) (HigherFirst432 p s) (HigherSecond432 (m+2) d)) (Fin r) Q → ℂ),
      let A := (higherAmbientPoly412 (higherLiteralProductPoly416 b)).map (MvPolynomial.eval z)
      let M := fanQuotientTail348 A⁻¹
      let priv : FanPrivate344 (HigherMarked365 m) Q (Fin (d+1)) :=
        fun i q j => M q (b.symm (.inl (e (higherMarkedRow365 i)),.inr j))
      z ∘ Sum.inl = Sum.elim (fun ij => vx ij.1 ij.2) (fun ij => vy ij.1 ij.2) ∧ A.det≠0 ∧
      (∀ l, vx (sel l)=Pi.single (.inl (mark l)) 1 ∧
        vy (sel l)=Sum.elim (Pi.single l 1) 0) ∧
      (∀ j, (P j * priv j).det≠0) ∧
      (∀ i, x i = M i.2 (b.symm ((higherScalarCell432 mark i.1).1,.inl (higherScalarCell432 mark i.1).2))) ∧
      y = fun i => (higherPhysicalGraph431 F priv P).val i.1 i.2.1 i.2.2 := by
  classical
  obtain ⟨W,hW,S,L,J,hJ,vx,vy,hx,hm,hi,hk⟩ := hR
  let A := fullCoreMap196 L (Sum.elim (fun j => (W.M j).mulVecLin) S)
  let v := fun j => productVector196 (vx j) (vy j)
  have hs := higherLiteralSurj411 W S L
  have hc := higherLiteralCard411 A v hs hi hk
  have hr : Fintype.card J = r := by
    have hb := Fintype.card_congr b
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod] at hb
    change r + Fintype.card Q = Fintype.card (Fin p ⊕ Fin s) * Fintype.card (Fin (m + 2) ⊕ Fin (d + 1)) at hb
    omega
  choose pinned hPinned using hm
  have pin_inj : Function.Injective pinned := by
    intro i j h
    by_contra hne
    have hh := (hPinned i).2.symm.trans ((congrArg vy h).trans (hPinned j).2)
    have hv := congrFun hh (Sum.inl i)
    simp [hne] at hv
  let fn : Fin r → J := Function.extend sel pinned (fun _ => Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,hr]) (sel ⟨0,by omega⟩))
  have hfn (i : Fin (m+2)) : fn (sel i)=pinned i :=
    sel.injective.extend_apply pinned _ i
  have hOn : Set.InjOn fn (Set.range sel) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
    rw [hfn,hfn] at hij
    exact congrArg sel (pin_inj hij)
  obtain ⟨f₀,hf₀⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq
    (t:=Finset.univ) (by simp [hr]) (show Set.MapsTo fn (Set.range sel) (↑(Finset.univ : Finset J)) by simp) hOn
  let eU : (↥(Finset.univ : Finset J)) ≃ J :=
    ⟨Subtype.val,fun j => ⟨j,Finset.mem_univ j⟩,fun _ => rfl,fun _ => rfl⟩
  let f := f₀.trans eU
  have hf (i : Fin (m+2)) : f (sel i)=pinned i :=
    (hf₀ _ ⟨i,rfl⟩).trans (hfn i)
  have hk' (j : J) : A (v j)=0 := by
    apply LinearMap.mem_ker.mp
    rw [←hk]
    exact Submodule.subset_span ⟨j,rfl⟩
  obtain ⟨z,hz,hd,hM⟩ := higherLiteralAmbient416 b A (vx ∘ f) (vy ∘ f)
    (hi.comp f f.injective) (fun j => hk' (f j)) hs
  let T := (higherAmbientPoly412 (higherLiteralProductPoly416 b)).map (MvPolynomial.eval z)
  let M := fanQuotientTail348 T⁻¹
  let priv : FanPrivate344 (HigherMarked365 m) Q (Fin (d+1)) :=
    fun i q j => M q (b.symm (.inl (e (higherMarkedRow365 i)),.inr j))
  obtain ⟨hsc,hpr⟩ := higherFixedCells430 L (Sum.elim (fun j => (W.M j).mulVecLin) S) b T hM
  have hp : priv = fun i => W.M (e (higherMarkedRow365 i)) := by
    funext i q j
    change fanQuotientTail348 T⁻¹ q (b.symm (.inl (e (higherMarkedRow365 i)),.inr j)) = (W.M (e (higherMarkedRow365 i))).col j q
    simpa only [Sum.elim_inl,Matrix.mulVecLin_apply,Matrix.mulVec_single_one] using hpr (.inl (e (higherMarkedRow365 i))) j q
  refine ⟨vx ∘ f,vy ∘ f,z,hz,hd,?_,?_,?_,?_⟩
  · intro l
    exact ⟨by change vx (f (sel l))=_; rw [hf]; exact (hPinned l).1,
      by change vy (f (sel l))=_; rw [hf]; exact (hPinned l).2⟩
  · change ∀ j, (P j * priv j).det≠0
    rw [hp]
    exact hW.1
  · intro i
    change x i = fanQuotientTail348 T⁻¹ i.2 (b.symm ((higherScalarCell432 mark i.1).1,.inl (higherScalarCell432 mark i.1).2))
    rw [hx,hsc]
    rcases i with ⟨i,q⟩
    cases i <;> rfl
  · change y = fun i => (higherPhysicalGraph431 F priv P).val i.1 i.2.1 i.2.2
    rw [hW.2]
    funext i
    rw [higherPhysicalGraph_val431,hp]
    rfl

#print axioms higher_pinned_realized_readback569
end
end RectangularH3.FortyEight.SmallWide
