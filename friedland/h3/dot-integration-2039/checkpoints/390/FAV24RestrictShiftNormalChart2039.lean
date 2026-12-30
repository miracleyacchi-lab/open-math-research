import FAV24GeneralPhysicalChart2039
import FAV24NormalChartShift2039

namespace RectangularH3.FA2039S
open RectangularH3
noncomputable section
variable {a b c r : ℕ} {Q P H P' H' : Type*}
  [Fintype Q] [Fintype P] [Fintype P'] [DecidableEq Q] [DecidableEq H] [DecidableEq H']

/-- Restrict to genuine normal correction labels of the original actual
chart, and allow changes to dummy special/unused mark groups/rates.
The original cofactor support endpoints themselves must preserve the
normal group relation, normalized β/velocity and the common α shift.
This is a literal finite label gate, not a rank premise. -/
structure NormalChartRestriction2039 (C : PhysicalChart2039 a b c r Q P H) where
  select : P'↪P
  group : Fin r→H'
  center : H'→ℂ
  centerInj : Function.Injective center
  α β : Fin r→ℕ
  v : Fin r→Fin a→ℂ
  shift G : ℕ
  hG : 0<G
  crossMargin : ∀p,shift+C.A (select p)<G
  slopeDistinct : ∀q,C.l q≠C.u q→group (C.l q)=group (C.u q)→β (C.l q)≠β (C.u q)
  supportGroup : ∀q p,cofactorIndexSupport2039 C.src C.q0 C.qs q (select p)→
    (group (C.l q)=group (C.u q) ↔ C.group (C.l q)=C.group (C.u q))
  supportAlpha : ∀q p,cofactorIndexSupport2039 C.src C.q0 C.qs q (select p)→
    α (C.l q)=shift+C.α (C.l q) ∧ α (C.u q)=shift+C.α (C.u q)
  supportBeta : ∀q p,cofactorIndexSupport2039 C.src C.q0 C.qs q (select p)→
    β (C.l q)=C.β (C.l q) ∧ β (C.u q)=C.β (C.u q)
  supportVelocity : ∀q p,cofactorIndexSupport2039 C.src C.q0 C.qs q (select p)→
    v (C.l q)=C.v (C.l q) ∧ v (C.u q)=C.v (C.u q)

namespace NormalChartRestriction2039
variable {C : PhysicalChart2039 a b c r Q P H} (D : NormalChartRestriction2039 (P':=P') (H':=H') C)

def newA (p:P') := D.shift+C.A (D.select p)
def newB (p:P') := C.B (D.select p)

theorem lead_eq (i : Fin a) (q : Q) (p : P')
    (h:cofactorIndexSupport2039 C.src C.q0 C.qs q (D.select p)) :
    packetLeadRow2039 C.owner C.next C.l C.u D.group D.α D.β D.newA D.newB D.v i q p=
      C.lead i q (D.select p) :=
  normalLeadShift2039 C.owner C.next C.l C.u C.group D.group C.α C.β D.α D.β
    (C.A∘D.select) (C.B∘D.select) D.newA D.newB C.v D.v D.shift i q p
    (D.supportGroup q p h) (D.supportAlpha q p h).1 (D.supportAlpha q p h).2
    (D.supportBeta q p h).1 (D.supportBeta q p h).2 rfl rfl
    (congrFun (D.supportVelocity q p h).1 i) (congrFun (D.supportVelocity q p h).2 i)

/-- All original exact selected/complementary coordinates are retained.
No correction vector from a special/unused dummy mark is included. -/
def chart : PhysicalChart2039 a b c r Q P' H' where
  owner:=C.owner
  next:=C.next
  noFix:=C.noFix
  l:=C.l
  u:=C.u
  same:=C.same
  source:=C.source∘D.select
  evalMark:=C.evalMark∘D.select
  basis:=C.basis∘D.select
  src:=C.src∘D.select
  q0:=C.q0∘D.select
  qs:=C.qs∘D.select
  dest:=C.dest∘D.select
  hl0:=fun p=>C.hl0 (D.select p)
  hls:=fun p i=>C.hls (D.select p) i
  hu0:=fun p=>C.hu0 (D.select p)
  hus:=fun p i=>C.hus (D.select p) i
  nextOwner:=fun p i=>C.nextOwner (D.select p) i
  G:=D.G
  hG:=D.hG
  group:=D.group
  center:=D.center
  centerInj:=D.centerInj
  α:=D.α
  β:=D.β
  A:=D.newA
  B:=D.newB
  v:=D.v
  slopeDistinct:=D.slopeDistinct
  sameOrder:=by
    intro q p hs hne hg
    have h : cofactorIndexSupport2039 C.src C.q0 C.qs q (D.select p) := hs
    have ha := D.supportAlpha q p h
    have hb := D.supportBeta q p h
    change D.shift+C.A (D.select p)+min (D.β (C.l q)) (D.β (C.u q))≤
      C.B (D.select p)+min (D.α (C.l q)) (D.α (C.u q))
    rw [ha.1,ha.2,hb.1,hb.2]
    exact normalOrderShift2039 D.shift _ _ _ _ _ _
      (C.sameOrder q (D.select p) h hne ((D.supportGroup q p h).mp hg))
  crossOrder:=by
    intro q p _ _
    have hm:=D.crossMargin p
    change D.shift+C.A (D.select p)<C.B (D.select p)+D.G+min (D.α (C.l q)) (D.α (C.u q))
    omega
  isolation:=by
    intro i q p hi hs
    have h : cofactorIndexSupport2039 C.src C.q0 C.qs q (D.select p) := hs
    exact (D.lead_eq i q p h).trans (C.isolation i q (D.select p) hi h)

end NormalChartRestriction2039
#print axioms NormalChartRestriction2039.lead_eq
#print axioms NormalChartRestriction2039.chart
end
end RectangularH3.FA2039S
