import U2RelayWide
import U2RegularRelation
namespace RectangularH3.U2Jan.Relay.Plan
open Interpolate RectangularH3.DuetU2 Finset Compact
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9900000
set_option maxRecDepth 35000
variable {a b c r : ℕ} (u : Relay.Plan a) (g : Fin a)

/-- Normalize the rows off their destination. -/
def pencil (J : Matrix u.Link u.Point ℂ) : Matrix u.Link u.Point ℂ :=
  Matrix.of fun h x =>
    let i := h.1
    let j := h.2.1
    let t := if h.2.2 then (if j.val<u.v i then A i else B i) else next59 i
    if u.blk x=t then J h x else signVec (u.L i j) (u.R i j) h.2.2 x

theorem fits_pencil (J : Matrix u.Link u.Point ℂ) : Fits u.links (u.pencil J) 1 := by
  constructor
  · rintro ⟨x,j⟩ t nt
    change u.blk t≠next59 x.1 at nt
    change (if u.blk t=next59 x.1 then _ else _) = _
    rw [if_neg nt,one_mul]
    rfl
  rintro ⟨x,j⟩ hx k ne alt t nt
  change u.tag x=2 at hx
  change k≠(if u.tag x=2 then (if j.val<u.v x.1 then B x.1 else A x.1) else _) at ne
  change k=A x.1 ∨ k=B x.1 at alt
  rw [if_pos hx] at ne
  have k0 : k=(if j.val<u.v x.1 then A x.1 else B x.1) := by
    split
    next h => rw [if_pos h] at ne;exact alt.resolve_right ne
    next h => rw [if_neg h] at ne;exact alt.resolve_left ne
  rw [k0] at nt
  change (if u.blk t=(if j.val<u.v x.1 then A x.1 else B x.1) then _ else _) = _
  rw [if_neg nt,one_mul]
  rfl

def awayRows {X : Type} (Y : Matrix u.Point X ℂ) : Matrix u.Point X ℂ :=
  Matrix.of fun i j => if u.blk i=g then 0 else Y i j

def maskT (T : Matrix u.Point u.Point ℂ) : Matrix u.Point u.Point ℂ :=
  Matrix.of fun j i => if u.blk j=u.blk i ∧ u.tag j=u.tag i then T j i else 0

def maskZ {l : ℕ} (Z : u.Point → Fin l → ℂ) (j : u.Point) : Fin l → ℂ :=
  if u.blk j=g ∨ next59 (u.blk j)=g then 0 else Z j

/-- A local polynomial test. No invertibility condition, equation on Y,
    or pairwise disjoint destination coordinates are required. -/
def Raw (b c : ℕ) : Prop :=
  ∃ (J : Matrix u.Link u.Point ℂ) (W : Matrix u.Point u.Link ℂ)
    (Y : Matrix u.Point (Fin (b-u.M g)) ℂ) (T : Matrix u.Point u.Point ℂ)
    (Z : u.Point → Fin (c-(u.M g+u.M (prev59 g))) → ℂ) (x y : u.Point → ℂ),
    Glue.Distinct u.blk u.tag x ∧
    short191 u.blk u.tag A B x y u.pt u.p u.q u.toG g
      (move183 (u.maskT T) (Interpolate.clear (u.pencil J) (u.awayRows g W) (u.awayRows g Y)))
      (u.maskZ g Z) (u.maskT T)=⊤

theorem lift (bm : u.M g≤b) (cm : u.M g+u.M (prev59 g)≤c) (raw : u.Raw g b c) :
    Often (fun x : u.Point ⊕ u.Point → ℂ =>
      ∃ (m : Model u.links b) (T : Matrix u.Point u.Point ℂ) (z : u.Point → Fin c → ℂ),
      Sparse183 u.blk u.tag T ∧ hit187 u.blk next59 A B u.tag
        (Glue.U x) (Glue.V x) u.pt u.p u.q u.toG g m.D T z) := by
  classical
  obtain ⟨J,W,Y,T,Z,x,y,dist,full⟩ := raw
  have sp : Sparse183 u.blk u.tag (u.maskT T) := by
    intro j i h
    by_contra ne
    simp [maskT,ne] at h
  obtain ⟨m,off,nul,N,sparse,reg,test⟩ := perturb _ _ (u.fits (prev59 g)) (u.right (prev59 g))
    (u.away g) _ _ (u.fits_pencil J) (fun i e _ => if_pos e)
    (u.awayRows g Y) (fun i e _ => if_pos e) (u.maskZ g Z) _ sp full
  have hf (j : Fin (u.M g)) : u.blk (u.house g j)=g := rfl
  obtain ⟨P,lp,vals⟩ := add_rows g m.L m.W m.inv off (u.house g) hf
  have zero (j : Fin (u.M g)) : m.D (u.house g j)=0 := funext (nul _ (hf j))
  have good := Glue.generic_short u.blk next59 A B u.tag u.pt u.p u.q u.toG m.Dv g
    (move183 N m.D) (u.maskZ g Z) N m.valid (Sum.elim x y) dist test
  have ht : c=Fintype.card (zset193 u.blk next59 g)+(c-(u.M g+u.M (prev59 g))) := by
    rw [←Nat.card_eq_fintype_card,u.dropped,Nat.add_sub_of_le cm]
  have z0 (i : u.Point) (hi : i ∈ zset193 u.blk next59 g) : u.maskZ g Z i=0 :=
    if_pos (show u.blk i=g ∨ next59 (u.blk i)=g from hi)
  refine good.mono (fun t ht' => ?_)
  let D : u.Point → Aux (u.M g) (b-u.M g) := fun i => (P i,m.D i)
  let ψ := LinearMap.snd ℂ (Fin (u.M g) → ℂ) (Fin (b-u.M g) → ℂ)
  obtain ⟨φ,z,hit⟩ := reduce193 u.blk next59 A B u.tag (Glue.U t) (Glue.V t)
    u.pt u.p u.q u.toG g D ψ N (u.maskZ g Z) (Nat.add_sub_of_le bm).symm ht sparse reg
    (enough_rows g P m.D (u.house g) hf vals zero) z0 ht'
  exact ⟨⟨m.L,m.W,Matrix.of (φ ∘ D),m.fits,m.inv,mapped_zero m.L P m.D lp m.zero φ⟩,N,z,sparse,hit⟩

theorem from_raw (size : Fintype.card u.Point=r)
    (wide : ∀i,b+u.h i≤u.M i+u.M (next59 i))
    (bound : ∀i,u.M i≤b ∧ u.M i+u.M (prev59 i)≤c)
    (h : ∀i,u.Raw i b c) : GridSpan a b c r := by
  have all := Often.all (fun i => u.lift i (bound i).1 (bound i).2 (h i))
  obtain ⟨x,hx,hy⟩ := ((Glue.distinct u.blk u.tag).both all).get
  exact Interpolate.grid u.links (by have := u.lo;omega) size (Glue.U x) (Glue.V x) hx (u.adjacent wide) hy

#print axioms lift
#print axioms from_raw
end
end RectangularH3.U2Jan.Relay.Plan
