import U2DualRows
namespace RectangularH3.U2Jan.Relay.Plan
open Compact Interpolate Finset RectangularH3.DuetU2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 35000
variable {a b k d m : ℕ} (u : Relay.Plan a)

variable (g : Fin a)
def merged : Shape u.Major u.blk next59 A B u.tag u.pt u.p u.q u.toG where
  plus k := u.mainOf (u.links.plus k)
  minus k := u.mainOf (u.links.minus k)
  slots := u.links.slots
  dest := u.links.dest

def patchMajor (L : Matrix u.Major u.Point ℂ) : Matrix u.Major u.Point ℂ :=
  Matrix.of fun j x => if u.blk x=g then u.joinedRows j x else L j x

theorem patch_eq {J : Type} (L : Matrix u.Major u.Point ℂ) (W : Matrix u.Point J ℂ)
    (off : ∀x,u.blk x=g → ∀ j,W x j=0) : u.patchMajor g L * W=L*W := by
  ext j i
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro x _
  by_cases e : u.blk x=g
  · rw [off x e,mul_zero,mul_zero]
  simp [patchMajor,e]

theorem away_source (h : u.Link) (x : u.Point) (e : u.blk x≠h.1) : u.sources h x=0 :=
  (u.block_zero (u.orig h) x (Ne.symm e)).1

theorem patch_ok (L : Matrix u.Major u.Point ℂ)
    (hL : ∀ j x,u.blk x≠u.sink g j → L j x=u.joinedRows j x)
    (h : u.Link) (x : u.Point) (e : u.blk x≠u.target h) :
    u.patchMajor g L (u.mainOf h) x=u.sources h x := by
  let j := u.mainOf h
  have f : j.val=h ∨ u.twin j=h := u.twin_cases h
  have keep : u.patchMajor g L j x=u.joinedRows j x := by
    simp only [patchMajor,Matrix.of_apply]
    split
    · rfl
    next ne =>
      apply hL
      unfold sink
      split
      next same =>
        have v : j.val=h := f.elim id (fun eq=>same.symm.trans eq)
        rw [v];exact e
      exact ne
  rw [show u.mainOf h=j from rfl,keep]
  unfold joinedRows
  rw [Matrix.of_apply]
  by_cases s : u.twin j=j.val
  · have v : j.val=h := f.elim id (fun eq=>s.symm.trans eq)
    rw [if_pos s,add_zero,v]
  rw [if_neg s]
  obtain ⟨_,v,y,_⟩ := u.second j s
  rcases f with q|q
  · rw [u.away_source (u.twin j) x (by rw [v,q];exact e),add_zero,q]
  rw [u.away_source j.val x (by rw [←y,q];exact e),zero_add,q]

theorem patch_fits (L : Matrix u.Major u.Point ℂ)
    (hL : ∀ j x,u.blk x≠u.sink g j → L j x=u.joinedRows j x) :
    Fits u.merged (u.patchMajor g L) 1 := by
  constructor
  · intro k i ne
    rw [one_mul]
    exact u.patch_ok g L hL (u.links.plus k) i ne
  rintro ⟨x,j⟩ hx l ne alt i nt
  change u.tag x=2 at hx
  change l≠(if u.tag x=2 then (if j.val<u.v x.1 then B x.1 else A x.1) else _) at ne
  change l=A x.1 ∨ l=B x.1 at alt
  rw [if_pos hx] at ne
  have k0 : l=(if j.val<u.v x.1 then A x.1 else B x.1) := by
    split
    next he => rw [if_pos he] at ne;exact alt.resolve_right ne
    next he => rw [if_neg he] at ne;exact alt.resolve_left ne
  rw [k0] at nt
  rw [one_mul]
  exact u.patch_ok g L hL (u.links.minus ⟨x,j⟩) i nt

#print axioms patch_fits
end
end RectangularH3.U2Jan.Relay.Plan
