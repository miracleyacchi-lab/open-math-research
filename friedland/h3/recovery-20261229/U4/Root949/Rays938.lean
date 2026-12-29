import Cols937
namespace RectangularH3.Join914.Shift
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside Outside.Batch Outside.Batch.Atlas MvPolynomial _root_.RectangularH3.Join914.Odd
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 13700000
set_option maxRecDepth 128000
variable {a b c r s v w p:ℕ} (B:Shift a b c r s v w)
abbrev Row (a b w:ℕ) (h:Fin v):=Block.Row a b (Sum.inl (β:=Fin w) h)
theorem noSecond (p:PointPair B.G.K) (m:Fin v) (h:B.G.chart.reaches p (B.home m))
    (k:Fin 2) (e:(0:Fin 2)≠k):¬B.G.chart.reaches p (B.D.base ⟨.inl m,k⟩):=by
  intro t
  have ne:B.home m≠B.D.base ⟨.inl m,k⟩:=by
    intro eq
    exact e (eq_of_heq (Sigma.mk.inj (B.D.base.injective eq)).2)
  have away (l:Fin v):B.home l≠B.D.base ⟨.inl m,k⟩:=by
    intro eq
    have h':l=m:=Sum.inl.inj (congrArg Sigma.fst (B.D.base.injective eq))
    subst l;exact ne eq
  change B.G.grade _ =_ ∨ _ at h t
  rcases h with h|⟨_,_,h⟩ <;> rcases t with t|⟨_,_,t⟩
  · exact ne (h.symm.trans t)
  · rw [h,B.follow] at t
    exact away _ t
  · have d:=congrArg B.G.mate h
    rw [B.G.invol,B.follow] at d
    exact away _ (d.symm.trans t)
  exact ne (h.symm.trans t)

theorem projected (z:xyLabel a b r→ℂ) (m:Fin v) (F:Row a b w m→ℂ) (p:PointPair B.G.K)
    (ix:B.G.index (B.G.chart.chosen p)=1) (hit:B.G.chart.reaches p (B.home m)):
    (∑ i,F i*B.family z m i (.inr p))=
      seenAt z (Block.slice F (0:Fin 2)) (B.G.chart.m p) (B.G.chart.l p):=by
  rw [←primeEval]
  apply Finset.sum_congr rfl
  rintro ⟨k,i,j⟩ _
  change Fin 2 at k
  have lt:B.G.index (B.G.chart.chosen p)<s:=by have:=B.sz;omega
  have h:constantCoeff (B.lead p (B.D.base ⟨.inl m,k⟩))=(if (0:Fin 2)=k then 1 else 0):=by
    rw [lead,if_pos lt]
    have y:=B.G.chart.read p (B.D.base ⟨.inl m,k⟩)
    by_cases e:(0:Fin 2)=k
    · subst k
      rw [if_pos rfl]
      change B.G.chart.reaches p (B.D.base ⟨.inl m,(0:Fin 2)⟩) at hit
      simpa [hit] using y
    simpa [B.noSecond p m hit k e,e] using y
  simp only [family,atLayer,layer,Matrix.map_apply,primeCol,map_mul,eval_C,eval_X,h]
  by_cases e:(0:Fin 2)=k <;> simp [e]

theorem bridges (z:xyLabel a b r→ℂ) {m l:Fin v} (ne:l≠m)
    (f:Row a b w l→ℂ) (g:Row a b w m→ℂ) {U V:Fin r}
    (both:Both B.G.chart (B.home l) (B.home m) U V)
    (eq:∀ j,(∑ i,f i*B.family z l i j)+(∑ i,g i*B.family z m i j)=0):
    seenAt z (Block.slice f (0:Fin 2)) U V+seenAt z (Block.slice g (0:Fin 2)) U V=0:=by
  obtain ⟨p,rfl,rfl,h,t⟩:=both
  have ix:B.G.index (B.G.chart.chosen p)=1:=by
    rcases h with h|⟨⟨ix,_⟩,_⟩
    · rcases t with t|⟨⟨ix,_⟩,_⟩
      · exact (ne (B.injHome (h.symm.trans t))).elim
      exact ix
    exact ix
  rw [←B.projected z l f p ix h,←B.projected z m g p ix t]
  exact eq (.inr p)
#print axioms bridges
end
end RectangularH3.Join914.Shift
