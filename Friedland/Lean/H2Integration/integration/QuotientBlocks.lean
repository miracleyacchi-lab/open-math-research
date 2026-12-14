import StripComplete

/-! Actual kernel and cokernel coordinates for a common quotient d.
The kernel occupies the long-left/short-right pairs. Its complementary
equations come from short-left/long-right pairs, with alternating signs. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open WeightedMoments OrderedPathWitness GroupedPathKernel ActualSupportRank
  ActualPathBlocks CanonicalMatrix Chain Matrix Module
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 7500
variable {d a g b e : ℕ}

abbrev longIn (d : ℕ) (i : Fin a) (k : Fin (d+1)) : Input (OrderedPathWitness.balanced d a g) :=
  ⟨.inl i,k⟩
abbrev shortOut (d : ℕ) (i : Fin e) (k : Fin (d+1)) : Output (OrderedPathWitness.balanced d b e) :=
  ⟨.inr i,k⟩

def pack (d g b : ℕ) (Z : Matrix (Fin a) (Fin e) ℂ) :
    ∀ i j, LinearMap.ker (pair (OrderedPathWitness.balanced d b e j) (OrderedPathWitness.balanced d a g i)).mulVecLin
  | .inl i, .inr j => gapOne d (Z i j)
  | .inl _, .inl _ => 0
  | .inr _, _ => 0

def embed (d g b : ℕ) : Matrix (Fin a) (Fin e) ℂ →ₗ[ℂ]
    Residual (OrderedPathWitness.balanced d a g) (OrderedPathWitness.balanced d b e) where
  toFun Z := (blockKernelEquiv _ _).symm (pack d g b Z)
  map_add' X Y := by
    rw [← map_add]
    congr 1
    funext i j
    rcases i with i|i <;> rcases j with j|j
    · simp [pack]
    · exact map_add (gapOne d) (X i j) (Y i j)
    · simp [pack]
    · simp [pack]
  map_smul' t X := by
    rw [RingHom.id_apply,← map_smul]
    congr 1
    funext i j
    rcases i with i|i <;> rcases j with j|j
    · simp [pack]
    · exact map_smul (gapOne d) t (X i j)
    · simp [pack]
    · simp [pack]

theorem coordinate (Z : Matrix (Fin a) (Fin e) ℂ) (i : Fin a) (j : Fin e) :
    (embed d g b Z).val (longIn d i (Fin.last d)) (shortOut d j 0)=Z i j := by
  change PathPencil.lift d (d+1) (fun _ => Z i j) 0 d=Z i j
  simp [PathPencil.lift,PathPencil.paddedParameter]

theorem dim (d a g b e : ℕ) :
    finrank ℂ (Residual (OrderedPathWitness.balanced d a g) (OrderedPathWitness.balanced d b e))=a*e := by
  rw [grouped_kernel_dimension]
  simp [OrderedPathWitness.balanced,Fintype.sum_sum_type]

def coords (d a g b e : ℕ) : Matrix (Fin a) (Fin e) ℂ ≃ₗ[ℂ]
    Residual (OrderedPathWitness.balanced d a g) (OrderedPathWitness.balanced d b e) :=
  LinearEquiv.ofBijective (embed d g b) (by
    have hi : Function.Injective (embed (a:=a) (e:=e) d g b) := by
      intro X Y h
      ext i j
      rw [← coordinate (d:=d) (g:=g) (b:=b) X i j,h,coordinate]
    exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [dim,Module.finrank_matrix,Module.finrank_self,Fintype.card_fin,
        Fintype.card_fin,mul_one])).mp hi⟩)

def detect (d a g b e : ℕ) :
    Matrix (Output (OrderedPathWitness.balanced d a g)) (Input (OrderedPathWitness.balanced d b e)) ℂ →ₗ[ℂ] (Fin g × Fin b → ℂ) where
  toFun M q := readDiag (d+1) d d (fun k => M (shortOut d q.1 k.2) (longIn d q.2 k.1))
  map_add' X Y := by
    funext q
    exact map_add (readDiag (d+1) d d) (fun k => X (shortOut d q.1 k.2) (longIn d q.2 k.1))
      (fun k => Y (shortOut d q.1 k.2) (longIn d q.2 k.1))
  map_smul' t X := by
    funext q
    exact map_smul (readDiag (d+1) d d) t (fun k => X (shortOut d q.1 k.2) (longIn d q.2 k.1))

theorem detect_zero (X : Matrix (Input (OrderedPathWitness.balanced d a g)) (Output (OrderedPathWitness.balanced d b e)) ℂ) :
    detect d a g b e (paired (OrderedPathWitness.balanced d a g) (OrderedPathWitness.balanced d b e) X)=0 := by
  funext q
  let s := OrderedPathWitness.balanced d a g
  let t := OrderedPathWitness.balanced d b e
  have he : (fun k : Out (d+1) d => paired s t X (shortOut d q.1 k.2) (longIn d q.2 k.1)) =
      (pair (d+1) d).mulVecLin (block s t X (.inr q.1) (.inl q.2)) := by
    funext k
    exact block_action s t X (.inr q.1) (.inl q.2) k.2 k.1
  change readDiag (d+1) d d _ = 0
  rw [he]
  exact DFunLike.congr_fun (read_kills (l:=d+1) (s:=d) (d:=d) le_rfl (Nat.lt_succ_self d))
    (block s t X (.inr q.1) (.inl q.2))

theorem detect_onto (d a g b e : ℕ) : Function.Surjective (detect d a g b e) := by
  intro y
  let f : Fin a ⊕ Fin g → Fin b ⊕ Fin e → ℂ :=
    Sum.elim (fun _ _ => 0) (fun i => Sum.elim (fun j => y (i,j)) (fun _ => 0))
  let M : Matrix (Output (OrderedPathWitness.balanced d a g)) (Input (OrderedPathWitness.balanced d b e)) ℂ :=
    fun i j => if j.2.val=0 then f i.1 j.1 else 0
  refine ⟨M,?_⟩
  funext q
  change projectAt d (zeroOut (fun k : Out (d+1) d => M (shortOut d q.1 k.2) (longIn d q.2 k.1)))=_
  unfold projectAt
  rw [Finset.sum_eq_single 0]
  · simp [zeroOut,M,shortOut,longIn,f]
  · intro i _ hi
    simp [zeroOut,M,shortOut,longIn,hi]
  · simp
#print axioms coords
#print axioms detect_zero
#print axioms detect_onto
end
end ResearchVerification.Friedland.RectH2.CommonFloor
