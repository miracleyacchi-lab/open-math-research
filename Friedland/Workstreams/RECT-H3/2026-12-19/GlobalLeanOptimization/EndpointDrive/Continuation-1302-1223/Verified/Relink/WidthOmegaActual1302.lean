import WidthOldYRank1302
namespace RectangularH3.WidthStep
open Matrix MvPolynomial

/-- Actual §5.7 common old bank intersection. The secured column e is
excluded from the combined span used to expand it. In the high bank its
coefficient is consequently exactly 1. The low augmented bank's
injectivity certifies e is not in the low span. -/
theorem omega_from_real_banks1302 {B P H : Type*}
    [Fintype B] [Fintype P] [Fintype H]
    (e : B→ℂ) (F : Matrix B P ℂ) (G : Matrix B H ℂ)
    (hD : Function.Surjective (Matrix.fromCols F G).mulVec)
    (hF : Function.Injective (Matrix.fromCols (Matrix.of (fun i (_:Unit)=>e i)) F).mulVec)
    (hG : Function.Injective (Matrix.fromCols (Matrix.of (fun i (_:Unit)=>e i)) G).mulVec) :
    ∃ ω : B→ℂ, ∃ u : Unit⊕P→ℂ, ∃ w : H→ℂ,
      (Matrix.fromCols (Matrix.of (fun i (_:Unit)=>e i)) F).mulVec u=ω ∧
      G.mulVec w=ω ∧ u (.inl ())=1 ∧
      (∀ u', (Matrix.fromCols (Matrix.of (fun i (_:Unit)=>e i)) F).mulVec u'=ω → u'=u) ∧
      (∀ w', G.mulVec w'≠e) := by
  classical
  obtain ⟨x,hx⟩ := hD e
  let ω:=G.mulVec (x ∘ Sum.inr)
  let u : Unit⊕P→ℂ := Sum.elim (fun _=>1) (fun p=> -x (.inl p))
  have hs : F.mulVec (x ∘ Sum.inl)+ω=e := by
    simpa only [Matrix.fromCols_mulVec,ω] using hx
  have hU : (Matrix.fromCols (Matrix.of (fun i (_:Unit)=>e i)) F).mulVec u=ω := by
    change (Matrix.fromCols (Matrix.of (fun i (_:Unit)=>e i)) F).mulVec
      (Sum.elim (fun _=>1) (-(x ∘ Sum.inl)))=ω
    rw [Matrix.fromCols_mulVec_sumElim,Matrix.mulVec_neg]
    have hu : (Matrix.of (fun i (_:Unit)=>e i)) *ᵥ (fun _=>1)=e := by
      funext i
      simp [Matrix.mulVec,dotProduct]
    rw [hu,←hs]
    abel
  refine ⟨ω,u,x ∘ Sum.inr,hU,rfl,rfl,fun u' h=>hF (h.trans hU.symm),?_⟩
  intro w hw
  let z : Unit⊕H→ℂ := Sum.elim (fun _=>1) (-w)
  have hZ : (Matrix.fromCols (Matrix.of (fun i (_:Unit)=>e i)) G).mulVec z=0 := by
    change (Matrix.fromCols (Matrix.of (fun i (_:Unit)=>e i)) G).mulVec (Sum.elim (fun _=>1) (-w))=0
    rw [Matrix.fromCols_mulVec_sumElim,Matrix.mulVec_neg,hw]
    have hu : (Matrix.of (fun i (_:Unit)=>e i)) *ᵥ (fun _=>1)=e := by
      funext i
      simp [Matrix.mulVec,dotProduct]
    rw [hu,add_neg_cancel]
  have hZero : z=0 := hG (by rw [hZ,Matrix.mulVec_zero])
  exact one_ne_zero (congrFun hZero (.inl ()))

/-- Same original raw witness of the actual old labelled banks and ω.
This is not a free choice of ω independent of the original edge data. -/
theorem same_raw_omega1302 {E A B C P H : Type}
    [Fintype B] [Fintype P] [Fintype H] (e : E)
    (f : P→E) (g : H→E)
    (hF : Function.Injective (Sum.elim (fun _ : Unit=>e) f))
    (hG : Function.Injective (Sum.elim (fun _ : Unit=>e) g))
    (hD : Function.Injective (Sum.elim f g))
    (hcF : 1+Fintype.card P≤Fintype.card B)
    (hcG : 1+Fintype.card H≤Fintype.card B)
    (hcD : Fintype.card B≤Fintype.card P+Fintype.card H) :
    ∃ v : WidthRaw E A B C→ℂ,∃ ω : B→ℂ,∃ u : Unit⊕P→ℂ,∃ w : H→ℂ,
      ((oldYPoly1302 (Sum.elim (fun _ : Unit=>e) f)).map (eval v)).mulVec u=ω ∧
      ((oldYPoly1302 g).map (eval v)).mulVec w=ω ∧ u (.inl ())=1 ∧
      (∀ u', ((oldYPoly1302 (Sum.elim (fun _ : Unit=>e) f)).map (eval v)).mulVec u'=ω → u'=u) ∧
      (∀ w', ((oldYPoly1302 g).map (eval v)).mulVec w'≠fun i=>v (.inl (e,i))) := by
  obtain ⟨v,hD',hF',hG'⟩ := old_Y_omega_rank_open1302 (A:=A) (C:=C)
    e f g hF hG hD hcF hcG hcD
  let F : Matrix B P ℂ := (oldYPoly1302 f).map (eval v)
  let G : Matrix B H ℂ := (oldYPoly1302 g).map (eval v)
  have hMatD : (oldYPoly1302 (Sum.elim f g)).map (eval v)=Matrix.fromCols F G := by
    ext i (j|j) <;> rfl
  have hMatF : (oldYPoly1302 (Sum.elim (fun _ : Unit=>e) f)).map (eval v)=
      Matrix.fromCols (Matrix.of (fun i (_:Unit)=>v (.inl (e,i)))) F := by
    ext i (j|j)
    · simp [oldYPoly1302,Matrix.map_apply,Matrix.fromCols_apply_inl]
    · rfl
  have hMatG : (oldYPoly1302 (Sum.elim (fun _ : Unit=>e) g)).map (eval v)=
      Matrix.fromCols (Matrix.of (fun i (_:Unit)=>v (.inl (e,i)))) G := by
    ext i (j|j)
    · simp [oldYPoly1302,Matrix.map_apply,Matrix.fromCols_apply_inl]
    · rfl
  rw [hMatD] at hD'
  rw [hMatF] at hF'
  rw [hMatG] at hG'
  obtain ⟨ω,u,w,hU,hW,hu,uniq,nlo⟩:=omega_from_real_banks1302 _ F G hD' hF' hG'
  exact ⟨v,ω,u,w,by rwa [hMatF],hW,hu,fun u' h=>uniq u' (by rwa [hMatF] at h),nlo⟩

#print axioms omega_from_real_banks1302
#print axioms same_raw_omega1302
end RectangularH3.WidthStep
