import ProjectiveTrace

/-! PROJECTIVE_RECORD §4. Choose one shared evaluation chart, not
potentially incompatible witnesses, for all anchor and tail tests.
The omitted tail vectors are chosen from the batches of visits. -/
namespace RectangularH3.Projective
open Matrix MvPolynomial
noncomputable section
variable {K H J D L : Type*} [Field K] [Fintype H]

def FullEval (w : J → H → K) : Prop :=
  ∀ (e : H ↪ J) (v : H → K), (∀ i, ∑ h, w (e i) h * v h = 0) → v = 0

theorem evaluation_open (K H J : Type*) [Field K] [Fintype H] [Fintype J] :
    Contact.Generic (fun w : J × H → K => FullEval (fun j h => w (j,h))) := by
  classical
  let : Fintype (H ↪ J) := Fintype.ofFinite _
  apply Contact.generic_forall
  intro e
  let M : Matrix H H (MvPolynomial (J × H) K) := of fun i h => X (e i,h)
  let w : J × H → K := fun p => Function.extend e
    (fun i h => if i = h then (1 : K) else 0) 0 p.1 p.2
  have hw : M.map (eval w) = 1 := by
    ext i h
    simp [M,w,e.injective.extend_apply,Matrix.one_apply]
  have hs : Function.Surjective (M.map (eval w)).mulVec := by
    rw [hw]
    exact Matrix.mulVec_surjective_iff_isUnit.mpr isUnit_one
  apply (Contact.generic_surjective M ⟨w,hs⟩).mono
  intro u hu v hv
  have hunit := Matrix.mulVec_surjective_iff_isUnit.mp hu
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  apply hi
  rw [Matrix.mulVec_zero]
  funext i
  simpa [M,mulVec_apply_eq_sum] using hv i

variable [Fintype D]

/-- An embedding for each tail chooses d batches of h visits without
repeating the same owner column. Equal images at distinct tails are legal. -/
def batch [DecidableEq D] (e : L → D × H ↪ J) (j : J) (l : L) (i : D) : K :=
  Function.extend (e l) (fun p => if i = p.1 then (1 : K) else 0) 0 j

theorem batch_test [DecidableEq D] (e : L → D × H ↪ J) (w : J → H → K)
    (hw : FullEval w) (y : L → D → H → K)
    (hz : ∀ l d i, ∑ t, (∑ h, w (e l (d,i)) h * y l t h) *
      batch (K:=K) e (e l (d,i)) l t = 0) :
    ∀ l d, y l d = 0 := by
  intro l d
  let s : H ↪ J := ⟨fun i => e l (d,i),fun _ _ h =>
    congrArg Prod.snd ((e l).injective h)⟩
  apply hw s
  intro i
  change ∑ h, w (e l (d,i)) h * y l d h = 0
  simpa [batch,(e l).injective.extend_apply] using hz l d i

#print axioms evaluation_open
#print axioms batch_test
end
end RectangularH3.Projective
