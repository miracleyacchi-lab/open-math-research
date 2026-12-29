import Shift935
namespace RectangularH3.Join914.Shift
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside.Batch MvPolynomial
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 13500000
set_option maxRecDepth 136000
variable {a b c r s v w:ℕ} (B:Shift a b c r s v w)
theorem markedLive (p:PointPair B.G.K) (q:Fin c)
    (hit:B.G.chart.reaches p q) (sq:B.G.single q) :
    B.G.index (B.G.chart.chosen p)<s:=by
  rcases hit with h|⟨⟨h,_⟩,_⟩
  · let t:=B.G.chart.chosen p
    have hlt:B.G.index t<B.G.K (B.G.origin t):=(B.G.mark.symm t).2.isLt
    by_contra! big
    rw [←h] at sq
    exact B.dummy _ _ big hlt sq
  have:=B.sz
  omega
theorem liveRay (p:PointPair B.G.K) (q:Fin c) (sq:B.G.single q):
    constantCoeff (B.lead p q)=(if B.G.chart.reaches p q then 1 else 0):=by
  have rd:constantCoeff (B.G.chart.lead p q)=(if B.G.chart.reaches p q then 1 else 0):=by
    simpa using B.G.chart.read p q
  unfold lead
  split
  · exact rd
  next h=>rw [if_neg (fun e=>h (B.markedLive p q e sq)),map_zero]

theorem singleMatrix (u:xyLabel a b r→ℂ) (q:Fin c) (sq:B.G.single q):
    atLayer B.G.chart B.src B.lead u q=B.G.chart.atLayer u q:=by
  ext ⟨i,j⟩ col
  rcases col with ⟨t,i'|j'|q'⟩|p
  · by_cases e:B.G.chart.o t=q <;> simp [atLayer,layer,Chart.atLayer,Chart.layer,B.onSolo _ q sq,e]
  · by_cases e:B.G.chart.o t=q <;> simp [atLayer,layer,Chart.atLayer,Chart.layer,B.onSolo _ q sq,e]
  · rfl
  by_cases e:B.G.chart.reaches p q <;> simp [atLayer,layer,Chart.atLayer,Chart.layer,B.liveRay _ q sq,e]

def edge (p:B.D.Edge) : PointPair B.G.K :=
  ⟨p.2.val.1,⟨(Fin.castLE (B.sk _) p.2.val.2.1,Fin.castLE (B.sk _) p.2.val.2.2),
    fun e=>p.2.property.1 (Fin.ext (congrArg (@Fin.val (B.G.K p.2.val.1)) e))⟩⟩
theorem left (p:B.D.Edge) : B.G.chart.l (B.edge p)=B.D.project.l p:=(B.point _ _).symm
theorem right (p:B.D.Edge) : B.G.chart.m (B.edge p)=B.D.project.m p:=(B.point _ _).symm
theorem edgeHit (p:B.D.Edge) :
    B.G.index (B.G.chart.chosen (B.edge p))<s ∧
    B.G.direct (B.edge p)=B.D.base ⟨p.1,start p.1⟩:=by
  obtain ⟨_,_,x,y⟩:=B.G.ordered (B.edge p)
  rw [B.left,B.right] at x
  rw [B.right] at y
  change _=max (B.G.index (B.D.point p.2.val.1 p.2.val.2.1))
    (B.G.index (B.D.point p.2.val.1 p.2.val.2.2)) at x
  change _=B.G.origin (B.D.point p.2.val.1 p.2.val.2.1) at y
  rw [(B.fronts _ _).2,(B.fronts _ _).2] at x
  rw [(B.fronts _ _).1] at y
  rw [x]
  refine ⟨?_,?_⟩
  · exact max_lt p.2.val.2.1.isLt p.2.val.2.2.isLt
  unfold Mixed912.direct Mixed912.grade
  rw [x,y]
  exact B.trace _ (max p.2.val.2.1 p.2.val.2.2) p.1 p.2.property.2.symm
theorem shareRay (p:B.D.Edge) (q:Fin c):
    constantCoeff (B.lead (B.edge p) q)=constantCoeff (B.D.project.lead p q):=by
  have h:B.G.chart.reaches (B.edge p) q ↔ B.D.base ⟨p.1,start p.1⟩=q:=by
    rw [←(B.edgeHit p).2]
    refine ⟨?_,Or.inl⟩
    rintro (k|⟨spec,u,_⟩)
    · exact k
    obtain ⟨ix,og⟩:=spec
    obtain ⟨_,_,x,y⟩:=B.G.ordered (B.edge p)
    rw [B.left,B.right] at x
    rw [B.right] at y
    change _=max (B.G.index (B.D.point p.2.val.1 p.2.val.2.1))
      (B.G.index (B.D.point p.2.val.1 p.2.val.2.2)) at x
    change _=B.G.origin (B.D.point p.2.val.1 p.2.val.2.1) at y
    rw [(B.fronts _ _).2,(B.fronts _ _).2] at x
    rw [(B.fronts _ _).1] at y
    have eq:B.G.grade (B.G.chart.chosen (B.edge p))=B.G.rt p.2.val.1 1:=by
      unfold Mixed912.grade
      rw [y,ix]
    have main:=B.plain _ _ _ p.2.property.2.symm (x.symm.trans ix)
    rw [eq] at u og
    exact (main u (y.symm.trans og)).elim
  rw [lead,if_pos (B.edgeHit p).1]
  change _=constantCoeff (B.D.lead p q)
  rw [B.D.ray]
  have k:=B.G.chart.read (B.edge p) q
  simpa [h,Atlas.unit] using k
#print axioms singleMatrix
#print axioms shareRay
end
end RectangularH3.Join914.Shift
