import BoseLocal26
import WideLocal26
import HeteroJoin26

namespace RectangularH3.ShortPencil.Steiner.Bose
noncomputable section

/-- Arbitrary counts of two- and three-planes. This is exact on the third
axis: no padding and no deletion of its last coordinate is involved. -/
theorem mixed_grid {a b u v t n r : ℕ} (hab : a≤b)
    (ht : 3≤t) (ha : t≤a) (h₃ : 3*(2*n+1)≤a)
    (hmark : u*t+v*(3*(2*n+1))≤r)
    (hpair : 2*(a*b)≤2*r+t*L a b)
    (htriple : 3*(a*b)≤3*r+(3*(2*n+1))*L a b) :
    GridSpan a b (2*u+3*v) r := by
  classical
  obtain ⟨P,fp,mark,hP,hF⟩ := Hetero.pair_local ht ha hab hpair
  let : Fintype P := fp
  have hm : u*Fintype.card P+v*Fintype.card (Fin (3*(2*n+1)))≤r := by
    rwa [hP,Fintype.card_fin]
  have h := Hetero.join_mix hm mark (moment (t:=3*(2*n+1))) hF
    (bose_local h₃ (h₃.trans hab) htriple)
  simpa only [Fintype.card_bool,Fintype.card_fin,Nat.mul_comm u 2,Nat.mul_comm v 3] using h

def MixedPlaneGate (a b c r : ℕ) : Prop :=
  a≤b ∧ ∃ u v t n,
    c=2*u+3*v ∧ 3≤t ∧ t≤a ∧ 3*(2*n+1)≤a ∧
    u*t+v*(3*(2*n+1))≤r ∧
    2*(a*b)≤2*r+t*L a b ∧ 3*(a*b)≤3*r+(3*(2*n+1))*L a b

theorem mixed_plane_grid {a b c r : ℕ} (h : MixedPlaneGate a b c r) : GridSpan a b c r := by
  obtain ⟨hab,u,v,t,n,rfl,ht,ha,h₃,hmark,hpair,htriple⟩ := h
  exact mixed_grid hab ht ha h₃ hmark hpair htriple

def MixedPlaneCertified (a b c : ℕ) : Prop :=
  let r := expected a b c
  MixedPlaneGate a b c r ∨ MixedPlaneGate a c b r ∨ MixedPlaneGate b c a r

theorem mixed_plane_certified_grid {a b c : ℕ} (h : MixedPlaneCertified a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact mixed_plane_grid h
  · exact Boundary.Matching.swap_last (mixed_plane_grid h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (mixed_plane_grid h))

#print axioms mixed_grid
#print axioms mixed_plane_certified_grid
end
end RectangularH3.ShortPencil.Steiner.Bose
