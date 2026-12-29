import Cast936
namespace RectangularH3.Join914.Shift
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside.Batch MvPolynomial
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 16500000
set_option maxRecDepth 136000
variable {a b c r s v w:ℕ} (B:Shift a b c r s v w)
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
    B.shareRay _ _,Block.mat,Block.layer]
  rfl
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
#print axioms columns
#print axioms singles
end
end RectangularH3.Join914.Shift
