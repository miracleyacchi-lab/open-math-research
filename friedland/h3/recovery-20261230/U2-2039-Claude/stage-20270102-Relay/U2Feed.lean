import U2LowAnchor
namespace RectangularH3.U2Jan.Relay.Plan
open Interpolate Compact Finset
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 28000
set_option Elab.async false
variable {a K : ℕ} (u : Relay.Plan a) (g : Fin a)
def padPoint (x : u.Point) : Prop := ∃ j, x.2=Sum.inr j
def live (x : u.Point) : Prop := u.blk x≠g ∧ next59 (u.blk x)≠g
def retained (x : u.Point) : Prop := u.live g x ∧ (u.padPoint x ∨ out181 u.tag u.blk A B x=g)

variable (S H : u.Point → Fin K → ℂ)

/-- Pad positions can be chosen arbitrarily. In the signed pairs an
    incoming ordinary row is fixed first, then the difference is set. -/
def feed : Matrix u.Point (Fin K) ℂ :=
  Matrix.of fun x =>
    let i := x.1
    if i=g ∨ next59 i=g then 0 else
    (match x.2 with
     | .inr _ => S x
     | .inl (j,t) =>
      if A i=g then
        if t ∧ u.v i≤j.val then S (u.L i j)+H (u.L i j) else S (u.L i j)
      else if B i=g then
        if t=false ∧ j.val<u.v i then S (u.R i j)-H (u.L i j) else S (u.R i j)
      else S x)

theorem nul (x : u.Point) (e : u.blk x=g) : u.feed g S H x=0 := by
  change x.1=g at e
  ext k
  simp [feed,e]

theorem kept (x : u.Point) (hx : u.retained g x) : u.feed g S H x=S x := by
  obtain ⟨⟨hi,hn⟩,cond⟩ := hx
  change x.1≠g at hi
  change next59 x.1≠g at hn
  rcases x with ⟨i,⟨j,t⟩|q⟩
  · cases t
    · have eq : A i=g := cond.resolve_left (by simp [padPoint])
      ext k
      simp [feed,hi,hn,eq,L]
    have eq : B i=g := cond.resolve_left (by simp [padPoint])
    have ne : A i≠g := fun e => (u.distinct i).2.2.2.2.2.1 (eq.trans e.symm)
    ext k
    simp [feed,hi,hn,ne,eq,R]
  ext k
  simp [feed,hi,hn]

theorem incoming (h : u.Link) (to_g : u.target h=g) (k : Fin K) :
    (u.sources*u.feed g S H) h k=0 := by
  rcases h with ⟨i,j,t⟩
  cases t
  · change next59 i=g at to_g
    simp [Matrix.mul_apply,sources,signVec,positive,Interpolate.unit,Pi.single_apply,
      add_mul,sum_add_distrib,ite_mul,feed,L,R,to_g]
  change (if j.val<u.v i then A i else B i)=g at to_g
  have eq : u.feed g S H (u.R i j)=u.feed g S H (u.L i j) := by
    ext x
    split at to_g
    next e => simp [feed,L,R,to_g,Nat.not_le.mpr e]
    next e =>
      have ne : A i≠g := fun eq => (u.distinct i).2.2.2.2.2.1 (to_g.trans eq.symm)
      simp [feed,L,R,to_g,e,ne]
  simp [Matrix.mul_apply,sources,signVec,negative,Interpolate.unit,Pi.single_apply,
    sub_mul,sum_sub_distrib,ite_mul,eq]

theorem gap (z : u.Event) (tag : u.tag (u.pt z)=2) (d : u.toG z=g) :
    u.feed g S H (u.q z)-u.feed g S H (u.p z)=H (u.p z) := by
  rcases z with ⟨⟨i,x⟩,j⟩
  obtain ⟨_,ha,hn,hb,hb',diff,_⟩ := u.distinct i
  unfold pt at tag
  rw [toG,if_pos tag] at d
  change (if j.val<u.v i then B i else A i)=g at d
  split at d
  next e =>
    subst g
    ext k
    simp [feed,q,p,L,R,e,Ne.symm hb,Ne.symm hb',Ne.symm diff]
  next e =>
    subst g
    ext k
    simp [feed,q,p,L,R,Nat.le_of_not_lt e,Ne.symm ha,Ne.symm hn]

#print axioms incoming
#print axioms kept
#print axioms gap
end
end RectangularH3.U2Jan.Relay.Plan
