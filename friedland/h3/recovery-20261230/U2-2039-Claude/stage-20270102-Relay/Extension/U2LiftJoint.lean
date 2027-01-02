import U2JointAdjacent
namespace RectangularH3.U2Jan.Relay.Plan
open Interpolate RectangularH3.DuetU2 Finset Compact
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9900000
set_option maxRecDepth 35000
variable {a b c r : ℕ} (u : Relay.Plan a) (g : Fin a)

theorem lift_joint (bm : u.M g≤b) (cm : u.M g+u.M (prev59 g)≤c) (raw : u.JointResult g (b-u.M g) (c-(u.M g+u.M (prev59 g)))) :
    Often (fun x : u.Point ⊕ u.Point → ℂ =>
      ∃ (m : Model u.merged b) (T : Matrix u.Point u.Point ℂ) (z : u.Point → Fin c → ℂ),
      Sparse183 u.blk u.tag T ∧ hit187 u.blk next59 A B u.tag
        (Glue.U x) (Glue.V x) u.pt u.p u.q u.toG g m.D T z) := by
  classical
  obtain ⟨m,N,Z,x,y,dist,off,nul,sparse,reg,z0,test⟩ := raw
  have hf (j : Fin (u.M g)) : u.blk (u.house g j)=g := rfl
  obtain ⟨P,lp,vals⟩ := add_rows g m.L m.W m.inv off (u.house g) hf
  have zero (j : Fin (u.M g)) : m.D (u.house g j)=0 := funext (nul _ (hf j))
  have good := Glue.generic_short u.blk next59 A B u.tag u.pt u.p u.q u.toG m.Dv g
    (move183 N m.D) Z N m.valid (Sum.elim x y) dist test
  have ht : c=Fintype.card (zset193 u.blk next59 g)+(c-(u.M g+u.M (prev59 g))) := by
    rw [←Nat.card_eq_fintype_card,u.dropped,Nat.add_sub_of_le cm]
  refine good.mono (fun t ht' => ?_)
  let D : u.Point → Aux (u.M g) (b-u.M g) := fun i => (P i,m.D i)
  let ψ := LinearMap.snd ℂ (Fin (u.M g) → ℂ) (Fin (b-u.M g) → ℂ)
  obtain ⟨φ,z,hit⟩ := reduce193 u.blk next59 A B u.tag (Glue.U t) (Glue.V t)
    u.pt u.p u.q u.toG g D ψ N Z (Nat.add_sub_of_le bm).symm ht sparse reg
    (enough_rows g P m.D (u.house g) hf vals zero) z0 ht'
  exact ⟨⟨m.L,m.W,Matrix.of (φ ∘ D),m.fits,m.inv,mapped_zero m.L P m.D lp m.zero φ⟩,N,z,sparse,hit⟩

theorem from_joint (size : Fintype.card u.Point=r)
    (cuts : ∀g i,u.reducedCuts g i (b-u.M g))
    (bound : ∀i,u.M i≤b ∧ u.M i+u.M (prev59 i)≤c)
    (h : ∀i,u.JointResult i (b-u.M i) (c-(u.M i+u.M (prev59 i)))) : GridSpan a b c r := by
  have all := Often.all (fun i => u.lift_joint i (bound i).1 (bound i).2 (h i))
  obtain ⟨x,hx,hy⟩ := ((Glue.distinct u.blk u.tag).both all).get
  exact Interpolate.grid u.merged (by have := u.lo;omega) size (Glue.U x) (Glue.V x) hx (u.joint_adjacent (fun j => (bound j).1) cuts) hy

#print axioms lift_joint
#print axioms from_joint
end
end RectangularH3.U2Jan.Relay.Plan
