import EvenDivisorMarkedGeneric1520
namespace RectangularH3.EvenDivisor
open Matrix RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

/-- Transport the actual physical row roster to the original Fin B
coordinates, preserving all selected matrix entries and the same
corrected weight kernel. -/
theorem marked_reindex_explicit1550 {R J:Type*} [Fintype R] [Fintype J]
    {D m B k l:ℕ} (e:R≃Fin B)
    (sel:J↪PaperTestRows1405 D m)
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (Y:Matrix R (Fin m) ℂ)
    (w:Fin D→Fin m→ℂ) (u:ℕ) (P:Matrix (Fin k) (Fin 2×R) ℂ)
    (ht0:Function.Injective t)
    (hY:Function.Surjective Y.mulVec)
    (hw:∀j,Y.mulVec (w j)=0)
    (hRank:Function.Surjective ((paperRawQuotientTests1405 t ζ Y w u P).submatrix sel id).mulVec) :
    let p0:MarkedRaw1520 m l B k→ℂ :=
      Sum.elim (fun a=>P a.1 (a.2.1,e.symm a.2.2))
        (Sum.elim (Sum.elim (fun a=>ζ a.1 a.2) (fun a=>Y (e.symm a.2) a.1)) t)
    Function.Injective (markedRawT1520 p0) ∧
    Function.Surjective (markedRawY1520 p0).mulVec ∧
    (∀j,(markedRawY1520 p0).mulVec (w j)=0) ∧
    Function.Surjective ((paperRawQuotientTests1405
      (markedRawT1520 p0) (markedRawZ1520 p0) (markedRawY1520 p0) w u (markedRawP1520 p0)).submatrix sel id).mulVec := by
  classical
  dsimp only
  let p0:MarkedRaw1520 m l B k→ℂ :=
    Sum.elim (fun a=>P a.1 (a.2.1,e.symm a.2.2))
      (Sum.elim (Sum.elim (fun a=>ζ a.1 a.2) (fun a=>Y (e.symm a.2) a.1)) t)
  have ht:markedRawT1520 p0=t:=rfl
  have hz:markedRawZ1520 p0=ζ:=rfl
  have hy (v:Fin B) (i:Fin m):markedRawY1520 p0 v i=Y (e.symm v) i:=rfl
  have hp (r:Fin k) (h:Fin 2) (v:Fin B):
      markedRawP1520 p0 r (h,v)=P r (h,e.symm v):=rfl
  have hYread (x:Fin m→ℂ) (v:Fin B):
      (markedRawY1520 p0*ᵥx) v=(Y*ᵥx) (e.symm v):=rfl
  have hMoment (j:Fin D) (i:Fin m) (v:Fin B):
      markedMoment1405 t (markedRawY1520 p0) w u j i v=markedMoment1405 t Y w u j i (e.symm v):=rfl
  have hM:paperRawQuotientTests1405 (markedRawT1520 p0) (markedRawZ1520 p0)
      (markedRawY1520 p0) w u (markedRawP1520 p0)=paperRawQuotientTests1405 t ζ Y w u P := by
    rw [ht,hz]
    ext row rx
    rcases row with ⟨h|j,i⟩
    · change (∑ v:Fin B,markedRawP1520 p0 rx.1 (h,v)*markedRawY1520 p0 v i)*ζ i rx.2=_
      simp_rw [hy,hp]
      have hSum:=Equiv.sum_comp e.symm (fun v:R=> P rx.1 (h,v)*Y v i)
      exact congrArg (fun x:ℂ=>x*ζ i rx.2) hSum
    · change (∑ v:Fin B,markedRawP1520 p0 rx.1 (0,v)*markedMoment1405 t (markedRawY1520 p0) w u j i v)*ζ i rx.2=_
      simp_rw [hp,hMoment]
      have hSum:=Equiv.sum_comp e.symm (fun v:R=> P rx.1 (0,v)*markedMoment1405 t Y w u j i v)
      exact congrArg (fun x:ℂ=>x*ζ i rx.2) hSum
  change Function.Injective (markedRawT1520 p0) ∧ _
  refine ⟨ht0,?_,?_,?_⟩
  · intro y
    obtain ⟨x,hx⟩:=hY (y∘e)
    refine ⟨x,?_⟩
    funext v
    rw [hYread,hx,Function.comp_apply,e.apply_symm_apply]
  · intro j
    funext v
    rw [hYread,hw j]
    rfl
  · rw [hM]
    exact hRank

#print axioms marked_reindex_explicit1550
end
end RectangularH3.EvenDivisor
