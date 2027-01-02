import U2RowChart
import U2Relay73
namespace RectangularH3.U2Jan.Relay.Plan
open Interpolate RectangularH3.DuetU2 Compact
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
variable {a b c k l r : ℕ} (u : Relay.Plan a) (g : Fin a)

def target (h : u.Link) :=
  if h.2.2 then (if h.2.1.val<u.v h.1 then A h.1 else B h.1) else next59 h.1

def sources : Matrix u.Link u.Point ℂ :=
  Matrix.of fun h => signVec (u.L h.1 h.2.1) (u.R h.1 h.2.1) h.2.2

/-- The anchor has no third factor, interpolation speeds or spanning test. -/
def Anchor (k : ℕ) : Prop :=
  ∃ (J : Matrix u.Link u.Point ℂ) (W : Matrix u.Point u.Link ℂ) (Y : Matrix u.Point (Fin k) ℂ)
    (U : u.Link → Matrix (Fin k) u.Point ℂ),
    u.pencil J * W=1 ∧ (∀ i, u.blk i=g → ∀ h, W i h=0) ∧ u.pencil J * Y=0 ∧
    (∀ i, u.blk i=g → ∀ j, Y i j=0) ∧
    (∀ h, u.target h≠g → U h*Y=1) ∧ (∀ h i, u.blk i≠u.target h → ∀ j, U h j i=0)

/-- Only marks directed to g have to vanish; the other links are absent
    from this local test. -/
def Local (k l : ℕ) : Prop :=
  ∃ (D : Matrix u.Point (Fin k) ℂ) (T : Matrix u.Point u.Point ℂ)
    (Z : u.Point → Fin l → ℂ) (x y : u.Point → ℂ),
    (∀ i, u.blk i=g → ∀ j, D i j=0) ∧ (∀ h, u.target h=g → ∀ j, (u.sources*D) h j=0) ∧
    Sparse183 u.blk u.tag T ∧ (∀ i, i∈zset193 u.blk next59 g → Z i=0) ∧
    Glue.Distinct u.blk u.tag x ∧
    short191 u.blk u.tag A B x y u.pt u.p u.q u.toG g (move183 T D) Z T=⊤

theorem from_pair (anchor : u.Anchor g (b-u.M g))
    (test : u.Local g (b-u.M g) (c-(u.M g+u.M (prev59 g)))) : u.Raw g b c := by
  obtain ⟨J,W,Y,U,inv,off,zero,nul,sur,supp⟩ := anchor
  obtain ⟨D,T,Z,x,y,nulD,inc,sp,z0,dist,full⟩ := test
  have ok (h : u.Link) (t : u.target h=g) (j) : (u.pencil J*D) h j=0 := by
    rw [←inc h t j, Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : u.blk i=u.target h
    · rw [nulD i (e.trans t),mul_zero,mul_zero]
    change (if u.blk i=u.target h then J h i else u.sources h i)*_=_
    rw [if_neg e]
  have openSet := RowMove.chart u.blk g u.target (u.pencil J) W Y D U inv off zero sur supp ok
  let F := linear (fun j : Bool => if j then D else Y)
  let R : Bool → Matrix u.Point u.Point ℂ := fun j => if j then T else 1
  let M := matrix188 R
  have start : change186 u.blk u.tag (Pi.single true 1) M=T := sparse188 u.blk u.tag R true sp
  have endpt : val (Pi.single true 1) F=D := v_linear true (fun j : Bool => if j then D else Y)
  have good := moving_open (blk:=u.blk) (tag:=u.tag) (A:=A) (B:=B) (u:=x) (v:=y)
    (pt:=u.pt) (p:=u.p) (q:=u.q) (toG:=u.toG) (g:=g) M F Z (Pi.single true 1)
    (by rw [start,endpt];exact full)
  obtain ⟨z,⟨P,Q,right,away,coeff,kern⟩,hit⟩ := (openSet.both good).get
  let N := change186 u.blk u.tag z M
  have pen : u.pencil P=P := by
    ext h i
    change (if u.blk i=u.target h then P h i else u.sources h i)=_
    split
    · rfl
    next ne =>
      rw [coeff h i ne]
      exact (if_neg ne : (if u.blk i=u.target h then J h i else u.sources h i)=_).symm
  have eq1 : u.awayRows g Q=Q := by
    ext i h
    by_cases e : u.blk i=g <;> simp [awayRows,e]
    exact (away i e h).symm
  have eq2 : u.awayRows g (val z F)=val z F := by
    ext i j
    by_cases e : u.blk i=g
    · simp [awayRows,e,F,RowMove.blend,nul i e,nulD i e]
    simp [awayRows,e]
  have eq3 : u.maskT N=N := by
    ext i j
    simp [maskT,N,change186]
    exact fun h e f => (h e f).elim
  have eq4 : u.maskZ g Z=Z := by
    funext i
    unfold maskZ
    split
    next e => exact (z0 i e).symm
    rfl
  refine ⟨P,Q,val z F,N,Z,x,y,dist,?_⟩
  rw [pen,eq1,eq2,eq3,eq4,retained _ _ _ right kern]
  exact hit

theorem separated (size : Fintype.card u.Point=r)
    (wide : ∀i,b+u.h i≤u.M i+u.M (next59 i))
    (bound : ∀i,u.M i≤b ∧ u.M i+u.M (prev59 i)≤c)
    (geometry : ∀ i,u.Anchor i (b-u.M i))
    (rank : ∀ i,u.Local i (b-u.M i) (c-(u.M i+u.M (prev59 i)))) : GridSpan a b c r :=
  u.from_raw size wide bound (fun i => u.from_pair i (geometry i) (rank i))

#print axioms from_pair
#print axioms separated
end
end RectangularH3.U2Jan.Relay.Plan
