import U2Regular
namespace RectangularH3.U2Jan.Compact.Plan
open Interpolate RectangularH3.DuetU2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 30000
variable {a b c r k l : ℕ} (u : Plan a) (g : Fin a)

def maskT (T : Matrix u.Point u.Point ℂ) : Matrix u.Point u.Point ℂ :=
  Matrix.of fun j i => if u.blk j=u.blk i ∧ u.tag j=u.tag i then T j i else 0

def maskY (Y : Matrix u.Point (Fin k) ℂ) : Matrix u.Point (Fin k) ℂ :=
  Matrix.of fun j i => if u.blk j=g then 0 else Y j i

def maskZ (Z : u.Point → Fin l → ℂ) (j : u.Point) : Fin l → ℂ :=
  if u.blk j=g ∨ next59 (u.blk j)=g then 0 else Z j

/-- A receiver test on unconstrained arrays. No determinant condition on T
    is required. The rows of the kernel equation are eliminated by adjust. -/
def Raw (b c : ℕ) : Prop :=
  ∃ (B0 : Matrix u.Link u.Point ℂ)
    (Y : Matrix u.Point (Fin (b-u.M g)) ℂ)
    (T : Matrix u.Point u.Point ℂ)
    (Z : u.Point → Fin (c-(u.M g+u.M (prev59 g))) → ℂ)
    (x y : u.Point → ℂ),
    Glue.Distinct u.blk u.tag x ∧
    short191 u.blk u.tag A B x y u.pt u.p u.q u.toG g
      (move183 (u.maskT T) (adjust u.slots g B0 (u.maskY g Y))) (u.maskZ g Z) (u.maskT T)=⊤

theorem free_of_raw (bm : u.M g≤b) (cm : u.M g+u.M (prev59 g)≤c)
    (h : u.Raw g b c) : FreePatch u.slots g b c := by
  obtain ⟨B0,Y,T,Z,x,y,dist,full⟩ := h
  have sp : Sparse183 u.blk u.tag (u.maskT T) := by
    intro j i h
    by_contra ne
    simp [maskT,ne] at h
  obtain ⟨N,hs,hn,hr⟩ := regularize _ _ _ sp full
  refine ⟨u.M g,_,_,u.house g,B0,u.maskY g Y,N,u.maskZ g Z,x,y,
    (Nat.add_sub_of_le bm).symm,by rw [u.dropped,Nat.add_sub_of_le cm],fun _ => rfl,
    ?_,hs,hn,?_,dist,hr⟩
  · intro j
    have he : u.blk (u.house g j)=g := rfl
    funext i
    simp [maskY,he]
  intro i hi
  exact if_pos (show u.blk i=g ∨ next59 (u.blk i)=g from hi)

theorem from_raw (size : Fintype.card u.Point=r)
    (wide : ∀i,b+u.h i=u.M i+u.M (next59 i))
    (bound : ∀i,u.M i≤b ∧ u.M i+u.M (prev59 i)≤c)
    (h : ∀i,u.Raw i b c) : GridSpan a b c r :=
  u.corrected size wide (fun i => u.free_of_raw i (bound i).1 (bound i).2 (h i))

#print axioms from_raw
end
end RectangularH3.U2Jan.Compact.Plan
