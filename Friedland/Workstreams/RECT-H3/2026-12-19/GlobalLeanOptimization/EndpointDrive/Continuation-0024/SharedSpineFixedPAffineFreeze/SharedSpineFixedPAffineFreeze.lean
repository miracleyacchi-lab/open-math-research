import SharedSpineSchubertNormalAffineMatrix

namespace RectangularH3.SharedSpine
open Matrix MvPolynomial
variable {K D B : Type} [Field K] [DecidableEq B]
variable {b₀ k f d : ℕ}

def normalAffineLaterVariable (batch : Fin k → B) (first : B) :
    NormalFrameAffineVars b₀ k f d D → Prop
  | Sum.inr (Sum.inl (i,_,_)) => batch i ≠ first
  | _ => False

instance normalAffineLaterVariableDecidable (batch : Fin k → B) (first : B) :
    DecidablePred (normalAffineLaterVariable (b₀ := b₀) (f := f) (d := d) (D := D) batch first) := by
  intro z
  rcases z with z | (⟨i,j,l⟩ | z)
  · exact isFalse False.elim
  · unfold normalAffineLaterVariable
    infer_instance
  · exact isFalse False.elim

/-- All data from the first companion chart and the common scalar/dual frame
are literally fixed. Only original later H variables can change. -/
def normalAffineFrozenAssignment (batch : Fin k → B) (first : B)
    (base free : NormalFrameAffineVars b₀ k f d D → K) :
    NormalFrameAffineVars b₀ k f d D → K :=
  fun v => if normalAffineLaterVariable batch first v then free v else base v

noncomputable def normalAffineFreezeQ (batch : Fin k → B) (first : B)
    (base : NormalFrameAffineVars b₀ k f d D → K)
    (Q : MvPolynomial (NormalFrameAffineVars b₀ k f d D) K) :
    MvPolynomial (NormalFrameAffineVars b₀ k f d D) K :=
  aeval (fun v => if normalAffineLaterVariable batch first v then X v else C (base v)) Q

theorem normalAffineFreezeQ_eval (batch : Fin k → B) (first : B)
    (base free : NormalFrameAffineVars b₀ k f d D → K)
    (Q : MvPolynomial (NormalFrameAffineVars b₀ k f d D) K) :
    eval free (normalAffineFreezeQ batch first base Q) =
      eval (normalAffineFrozenAssignment batch first base free) Q := by
  change aeval free (normalAffineFreezeQ batch first base Q) = aeval _ Q
  rw [normalAffineFreezeQ, comp_aeval_apply]
  have he : (fun v => aeval free
      (if normalAffineLaterVariable batch first v then X v else C (base v))) =
      normalAffineFrozenAssignment batch first base free := by
    funext v
    by_cases h : normalAffineLaterVariable batch first v <;>
      simp [normalAffineFrozenAssignment, h]
  rw [he]

theorem normalAffineFreezeQ_ne_zero (batch : Fin k → B) (first : B)
    (base : NormalFrameAffineVars b₀ k f d D → K)
    (Q : MvPolynomial (NormalFrameAffineVars b₀ k f d D) K)
    (hb : eval base Q ≠ 0) :
    normalAffineFreezeQ batch first base Q ≠ 0 := by
  have hv : normalAffineFrozenAssignment batch first base base = base := by
    funext v
    simp [normalAffineFrozenAssignment]
  intro hz
  have he := normalAffineFreezeQ_eval batch first base base Q
  rw [hz,map_zero,hv] at he
  exact hb he.symm

omit [Field K] in
theorem normalAffineFrozenAssignment_laterH (batch : Fin k → B) (first : B)
    (base free : NormalFrameAffineVars b₀ k f d D → K)
    (i : Fin k) (h : batch i ≠ first) (j : Fin b₀ ⊕ D) (l : Fin d) :
    normalAffineFrozenAssignment batch first base free (Sum.inr (Sum.inl (i,j,l))) =
      free (Sum.inr (Sum.inl (i,j,l))) := by
  simp [normalAffineFrozenAssignment,normalAffineLaterVariable,h]

#print axioms normalAffineFreezeQ_eval
#print axioms normalAffineFreezeQ_ne_zero
end RectangularH3.SharedSpine
