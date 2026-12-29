import Mixed912
import Link70
section Pay70
open RectangularH3.Backwards107
open RectangularH3.Backwards107.U1AllOwner RectangularH3.Backwards107.U1AllOwner.Pair61
open scoped BigOperators Classical
open MvPolynomial
namespace RectangularH3.V24Central.Paired70
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 64000
variable {a b c r:ℕ}

namespace Mixed912
variable (G:Mixed912 a b c r)
lemma shared (q:Fin c) (h:G.paired (G.mate q)=1) :
    Both G.chart q (G.mate q) (G.u q) (G.v q) ∧ Both G.chart q (G.mate q) (G.v q) (G.u q):=by
  let i:Fin (G.K (G.tag (G.mate q))):=⟨0,by have:=G.cap (G.tag (G.mate q));omega⟩
  let j:Fin (G.K (G.tag (G.mate q))):=⟨1,by have:=G.cap (G.tag (G.mate q));omega⟩
  have ne:i≠j:=fun e=>Nat.zero_ne_one (congrArg Fin.val e)
  let p:PointPair G.K:=⟨G.tag (G.mate q),⟨(i,j),ne⟩⟩
  let p':PointPair G.K:=⟨G.tag (G.mate q),⟨(j,i),ne.symm⟩⟩
  have get (d:PointPair G.K)
      (w:(G.chart.m d=G.u q ∧ G.chart.l d=G.v q) ∨
         (G.chart.m d=G.v q ∧ G.chart.l d=G.u q)):
      G.chart.reaches d q ∧ G.chart.reaches d (G.mate q):=by
    obtain ⟨_,_,x,y⟩:=G.ordered d
    have ix:G.index (G.chart.chosen d)=1:=by
      rcases w with ⟨m,l⟩|⟨m,l⟩ <;> rw [x,m,l] <;> simp [u,v]
    have gr:G.grade (G.chart.chosen d)=G.mate q:=by
      unfold grade
      rw [ix,y]
      rcases w with ⟨m,_⟩|⟨m,_⟩ <;> rw [m] <;> simp only [u,v,G.origin0,G.origin1,G.chargeOne q h]
    have og:G.origin (G.chart.chosen d)=G.tag (G.grade (G.chart.chosen d)):=by
      rw [gr,y]
      rcases w with ⟨m,_⟩|⟨m,_⟩ <;> rw [m] <;> simp [u,v]
    exact ⟨.inr ⟨⟨ix,og⟩,by rw [gr];exact h,by rw [gr,G.invol q]⟩,.inl gr⟩
  exact ⟨⟨p,rfl,rfl,get p (.inl ⟨rfl,rfl⟩)⟩,⟨p',rfl,rfl,get p' (.inr ⟨rfl,rfl⟩)⟩⟩

lemma fromOne (q:Fin c) (p:PointPair G.K) (d:G.direct p=G.mate q)
    (one:G.index (G.chart.chosen p)=1 ∧ G.origin (G.chart.chosen p)=G.tag (G.direct p)):
    (G.chart.m p=G.u q ∧ G.chart.l p=G.v q) ∨
    (G.chart.m p=G.v q ∧ G.chart.l p=G.u q):=by
  obtain ⟨eq,ne,ix,base⟩:=G.ordered p
  have origin:G.origin (G.chart.m p)=G.tag (G.mate q):=by
    rw [←base,←d];exact one.2
  have one':=one.1
  have uv:G.origin (G.chart.l p)=G.tag (G.mate q):=eq.symm.trans origin
  rcases (show (G.index (G.chart.m p)=0 ∧ G.index (G.chart.l p)=1) ∨
     (G.index (G.chart.m p)=1 ∧ G.index (G.chart.l p)=0) by omega) with ⟨x,y⟩|⟨x,y⟩
  · exact .inl ⟨G.code _ _ (origin.trans (G.origin0 _).symm) (x.trans (G.index0 _).symm),
      G.code _ _ (uv.trans (G.origin1 _).symm) (y.trans (G.index1 _).symm)⟩
  exact .inr ⟨G.code _ _ (origin.trans (G.origin1 _).symm) (x.trans (G.index1 _).symm),
    G.code _ _ (uv.trans (G.origin0 _).symm) (y.trans (G.index0 _).symm)⟩

lemma bond (q:Fin c) (h:G.paired (G.mate q)=1):
    Bond G.chart q (G.mate q) (G.t0 (N (G.mate q))) (G.u q) (G.v q)
      (G.extra q) (G.pay q) (G.pay (G.mate q)):=by
  have l := G.low q h
  have a := G.far q h q (.inl rfl)
  have b := (G.apart (G.mate q)).2.2.1
  have ta:=G.tagAway (G.mate q)
  have ax:G.chart.o (G.t0 (N (G.mate q)))=N (G.mate q):=G.origin0 _
  have us:G.u q≠G.t0 (N (G.mate q)):=by
    intro e
    have t:=congrArg G.origin e
    rw [u,G.origin0,G.origin0] at t
    omega
  have vs:G.v q≠G.t0 (N (G.mate q)):=by
    intro e
    have t:=congrArg G.origin e
    rw [v,G.origin1,G.origin0] at t
    omega
  obtain ⟨one,two⟩:=G.shared q h
  refine ⟨a.1,by omega,by omega,G.origin0 _,us,vs,one,two,?_,?_⟩
  · intro x y e
    rcases e with ⟨p,rfl,rfl,d⟩|w
    · have z:=G.genuine q p d
      have w:=(G.far q h _ (.inr z)).2.2
      have o:=(G.ordered p).1
      have away (t:Fin r) (m:G.origin t=G.origin (G.chart.m p)):t≠G.t0 (N (G.mate q)):=by
        intro f
        rw [f,G.origin0] at m
        exact w m.symm
      refine .inr ⟨away _ rfl,away _ o.symm,p,rfl,rfl,.inl d,?_⟩
      rintro (r|⟨_,r,_⟩)
      · exact a.1 (d.symm.trans r)
      change G.paired (G.direct p)=1 at r
      rw [d] at r
      omega
    exact .inl w.2
  intro x y e
  rcases e with ⟨p,rfl,rfl,d⟩|w
  · by_cases m:G.index (G.chart.chosen p)=1 ∧ G.origin (G.chart.chosen p)=G.tag (G.direct p)
    · exact (G.fromOne q p d m).elim Or.inl (fun t=>.inr (.inl t))
    have z:=G.genuine (G.mate q) p d
    have o:=(G.ordered p).1
    have away (t:Fin r) (p0:G.origin t=G.origin (G.chart.m p)):t≠G.t0 (N (G.mate q)):=by
      intro f
      rw [f,G.origin0] at p0
      exact (G.apart (G.mate q)).2.1 (p0.symm ▸ z)
    refine .inr (.inr ⟨away _ rfl,away _ o.symm,p,rfl,rfl,.inl d,?_⟩)
    rintro (r|⟨r,_,_⟩)
    · exact a.1 (r.symm.trans d)
    exact m r
  have e:=w.1
  rw [G.invol q] at e
  omega
#print axioms bond
end Mixed912
end
end RectangularH3.V24Central.Paired70
end Pay70

section OddGrid61
open RectangularH3.Backwards107
open RectangularH3.Backwards107.U1AllOwner RectangularH3.Backwards107.U1AllOwner.Pair61
open scoped BigOperators Classical
open MvPolynomial
namespace RectangularH3.V24Central.Paired70
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 64000
variable {a b c r:ℕ}

namespace Mixed912
variable (G:Mixed912 a b c r)

def block (q:Fin c):Fin c:=if G.paired q=1 then G.mate q else q

lemma support (p:PointPair G.K) (q:Fin c) (h:G.chart.reaches p q):
    G.block (G.direct p)=G.block q:=by
  rcases h with h|⟨_,odd,e⟩
  · exact congrArg G.block h
  change G.paired (G.direct p)=1 at odd
  change G.mate (G.direct p)=q at e
  have v:=G.solo _ odd
  rw [←e,block,if_pos odd,block,if_neg (show G.paired (G.mate (G.direct p))≠1 by omega)]

theorem lone (q:Fin c) (valid:G.single q) (none:G.paired (G.mate q)=0):
    ∃z:xyLabel a b r→ℂ,Function.Surjective (G.chart.atLayer z q).mulVec:=by
  obtain ⟨z,hz⟩:=G.paid q valid
  let L:=(Pair61.pure G.chart.o q (G.inactive q) (G.pay q)).map (eval z)
  let W:=G.chart.atLayer z q
  have hit (j:Columns a b r):Hits W W (fun i=>L i j) (fun i=>L i j):=by
    rcases j with ⟨x,v⟩|⟨x,y⟩
    · unfold L
      rw [columnArm (G:=G.chart)]
      exact launchArm z q q x v
    unfold L
    rw [columnPair (G:=G.chart)]
    split
    · next d =>
        rcases d with ⟨eq,_⟩|h
        · subst y
          have t:=launchRadial (G:=G.chart) z q q q x
          rw [if_pos rfl] at t
          exact t
        rcases h with ⟨p,rfl,rfl,z0⟩|⟨w,_⟩
        · have t:=launchChord (G:=G.chart) z q q p
          rw [if_pos (show G.chart.reaches p q from .inl z0)] at t
          exact t
        omega
    exact Hits.zero
  refine ⟨z,?_⟩
  intro goal
  obtain ⟨v,hv⟩:=hz goal
  let col (j:Columns a b r):=v j • (fun i=>L i j)
  obtain ⟨w,p,_⟩:=Hits.sum (x:=col) (y:=col) (fun j=>(hit j).smul (v j))
  have e:(∑j,col j)=L.mulVec v:=by
    funext i
    simp [col,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
  exact ⟨w,p.trans (e.trans hv)⟩

theorem pair (q:Fin c) (valid:G.single q) (valid2:G.single (G.mate q)) (odd:G.paired (G.mate q)=1):
    ∃z:xyLabel a b r→ℂ,∀x y,Hits (G.chart.atLayer z q) (G.chart.atLayer z (G.mate q)) x y:=by
  have low:G.paired q=0:=G.low q odd
  have z0:G.inactive q={G.t0 (N (G.mate q))}:=by rw [inactive,if_neg (show G.paired q≠1 by omega),if_pos odd]
  have z1:G.inactive (G.mate q)={G.t0 (N (G.mate q))}:=by rw [inactive,if_pos odd]
  apply coupled (G.bond q odd)
  · rw [←z0]
    exact G.paid q valid
  rw [←z1]
  exact G.paid (G.mate q) valid2

lemma members {q d:Fin c} (h:G.block d=q):d=q ∨ (d=G.mate q ∧ G.paired (G.mate q)=1):=by
  by_cases odd:G.paired d=1
  · rw [block,if_pos odd] at h
    right
    rw [←h,G.invol d]
    exact ⟨rfl,odd⟩
  exact .inl (by rwa [block,if_neg odd] at h)

theorem singleGroup (q:Fin c) (v:G.single q) (u:G.single (G.mate q)) :
    ∃z:xyLabel a b r→ℂ,∀T:Fin c→Cells a b→ℂ,
      ∃w:J a b c r (PointPair G.K)→ℂ,∀d,G.block d=q→(G.chart.atLayer z d).mulVec w=T d:=by
  rcases G.binary (G.mate q) with low|high
  · obtain ⟨z,u⟩:=G.lone q v low
    refine ⟨z,?_⟩
    intro T
    obtain ⟨w,hit⟩:=u (T q)
    refine ⟨w,?_⟩
    intro d e
    have eq:=G.members e
    rw [show d=q by omega]
    exact hit
  obtain ⟨z,u⟩:=G.pair q v u high
  refine ⟨z,?_⟩
  intro T
  obtain ⟨w,lo,hi⟩:=u (T q) (T (G.mate q))
  refine ⟨w,?_⟩
  intro d h
  rcases G.members h with rfl|⟨rfl,_⟩
  · exact lo
  exact hi
#print axioms singleGroup
end Mixed912

end
end RectangularH3.V24Central.Paired70
end OddGrid61

