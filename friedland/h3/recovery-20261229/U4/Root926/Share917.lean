import Cast916
namespace RectangularH3.Join914.Blend
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside.Batch MvPolynomial
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 16500000
set_option maxRecDepth 136000
variable {a b c r s v w:ℕ} (B:Blend a b c r s v w)
def liftColumn : J a b c r B.D.Edge → J a b c r (PointPair B.G.K) :=
  Sum.map id B.edge
def family (z:xyLabel a b r→ℂ) (h:Fin v):
    Matrix (Block.Row a b (Sum.inl (β:=Fin w) h)) (J a b c r (PointPair B.G.K)) ℂ :=
  fun t col=>atLayer B.G.chart B.src B.lead z (B.D.base ⟨.inl h,t.1⟩) t.2 col
theorem columns (z:xyLabel a b r→ℂ) (h:Fin v) (i:Block.Row a b (Sum.inl (β:=Fin w) h))
    (col:J a b c r B.D.Edge) :
    B.family z h i (B.liftColumn col)=B.D.project.mat z (.inl h) i col:=by
  rcases i with ⟨k,x,y⟩
  rcases col with ⟨t,i|j|q⟩|p
  · simp only [family,liftColumn,Sum.map_inl,id,atLayer,layer,Matrix.map_apply,B.cc,Block.mat,Block.layer]
    rfl
  · simp only [family,liftColumn,Sum.map_inl,id,atLayer,layer,Matrix.map_apply,B.cc,Block.mat,Block.layer]
    rfl
  · rfl
  simp only [family,liftColumn,Sum.map_inr,atLayer,layer,Matrix.map_apply,B.left,B.right,
    B.shareRay _ _ (B.other h k),Block.mat,Block.layer]
  rfl
theorem shared (h:Fin v) (hit:B.D.full (.inl h) a b):
    ∃ z:xyLabel a b r→ℂ,∀ T:Fin c→Cells a b→ℂ,∃w:J a b c r (PointPair B.G.K)→ℂ,
      ∀ q,B.group q=.inl h→(atLayer B.G.chart B.src B.lead z q).mulVec w=T q:=by
  obtain ⟨z,u⟩:=hit
  have full:Function.Surjective (B.family z h).mulVec:=by
    apply Outside.dualSur
    intro f eq
    apply u
    intro col
    simp only [←B.columns z h _ col]
    exact eq (B.liftColumn col)
  refine ⟨z,fun T=>?_⟩
  obtain ⟨x,hx⟩:=full (fun i=>T (B.D.base ⟨.inl h,i.1⟩) i.2)
  refine ⟨x,?_⟩
  intro q eq
  obtain ⟨⟨i,k⟩,rfl⟩:=B.D.base.surjective q
  cases i with
  | inl h' =>
    simp [group] at eq
    subst h'
    funext j;exact congrFun hx (k,j)
  | inr h' =>simp [group] at eq
theorem singles (q:Fin c) :
    ∃ z:xyLabel a b r→ℂ,∀ T:Fin c→Cells a b→ℂ,∃w:J a b c r (PointPair B.G.K)→ℂ,
      ∀ i,B.group i=.inr q→(atLayer B.G.chart B.src B.lead z i).mulVec w=T i:=by
  have info (i:Fin c) (h:B.group i=.inr q):B.G.single i ∧ B.G.block i=q:=by
    obtain ⟨⟨g,k⟩,rfl⟩:=B.D.base.surjective i
    cases g with
    | inl h' =>simp [group] at h
    | inr h' =>
      have ok:=B.same h' k
      rw [B.alone _ ok] at h
      exact ⟨ok,Sum.inr.inj h⟩
  by_cases t:B.G.single q
  · obtain ⟨z,u⟩:=B.G.singleGroup q t (B.next q t)
    refine ⟨z,fun T=>?_⟩
    obtain ⟨y,e⟩:=u T
    refine ⟨y,fun i h=>?_⟩
    rw [B.singleMatrix _ _ (info i h).1]
    exact e i (info i h).2
  refine ⟨0,fun T=>⟨0,fun i h=>?_⟩⟩
  obtain ⟨si,e⟩:=info i h
  apply False.elim
  apply t
  rw [←e,Mixed912.block]
  split
  · exact B.next i si
  exact si
theorem grid (hit:∀ h,B.D.full (.inl h) a b):GridSpan a b c r:=by
  apply grouped B.G.chart B.src B.lead B.group (fun p=>B.group (B.G.direct p)) B.own B.bound B.move
  rintro (h|q)
  · exact B.shared h (hit h)
  exact B.singles q
#print axioms grid
end
end RectangularH3.Join914.Blend
