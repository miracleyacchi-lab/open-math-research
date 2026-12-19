import WideSharedLocal

namespace RectangularH3.Packet
open Filter Topology Matrix
noncomputable section
variable {a b c r : ℕ} {G J : Type*} [Fintype J]
variable (cls : Fin c → G) (g : G) (R : J → WideRow r a b c)

abbrev BlockAxes := {k : Fin c // cls k = g}

def wideScalarMatrix {I : Type*} (u : I → Coords a) (v : I → Coords b) :
    Matrix (Fin a × Fin b) I ℂ := Matrix.of fun p j => u j p.1 * v j p.2

/-- In the *same* limiting physical block, the separated scalar systems
are now allowed to be checked slice by slice. Each surviving pure row
must actually belong to the limiting span of the selected recipe. -/
theorem wide_local_block_rank_from_separated_slices
    {I : BlockAxes cls g → Type*} [∀ k, Fintype (I k)]
    (X : ℂ → ListOf r a) (Y : ℂ → ListOf r b)
    (u : ∀ k, I k → Coords a) (v : ∀ k, I k → Coords b)
    (hrow : ∀ k i, blockBox cls g (u k i) (v k i) (axis k.val) ∈
      limitRows (fun t => wideBlockSpace cls g R (X t) (Y t)))
    (hrank : ∀ k, Function.Surjective (wideScalarMatrix (u k) (v k)).mulVec) :
    ∃ x y, Function.Surjective (wideBlock cls g R x y).mulVec := by
  classical
  apply wide_block_rank_of_local_limit cls g R X Y
  let S := limitRows (fun t => wideBlockSpace cls g R (X t) (Y t))
  apply top_unique
  intro W _
  change W ∈ S
  have hSlice (k : BlockAxes cls g) :
      (fun p : WideBlockIndex cls g a b => W (p.1,p.2.1,k) * axis k.val p.2.2.val) ∈ S := by
    obtain ⟨coeff,he⟩ := hrank k (fun p => W (p.1,p.2,k))
    have hs : (fun p : WideBlockIndex cls g a b => W (p.1,p.2.1,k) * axis k.val p.2.2.val) =
        ∑ j, coeff j • blockBox cls g (u k j) (v k j) (axis k.val) := by
      ext p
      have h := congrFun he (p.1,p.2.1)
      change (wideScalarMatrix (u k) (v k)).mulVec coeff (p.1,p.2.1) = W (p.1,p.2.1,k) at h
      rw [Matrix.mulVec_apply_eq_sum] at h
      simp only [blockBox,box,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← h,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [wideScalarMatrix,Matrix.of_apply]
      ring
    rw [hs]
    exact S.sum_mem fun j _ => S.smul_mem _ (hrow k j)
  have hsum : (∑ k : BlockAxes cls g, (fun p : WideBlockIndex cls g a b =>
      W (p.1,p.2.1,k) * axis k.val p.2.2.val)) = W := by
    ext p
    simp only [Finset.sum_apply,axis,mul_ite]
    rw [Finset.sum_eq_single p.2.2]
    · simp
    · intro j _ hj
      have hn : j.val ≠ p.2.2.val := fun h => hj (Subtype.ext h)
      simp [hn]
    · simp
  rw [← hsum]
  exact S.sum_mem fun k _ => hSlice k

#print axioms wide_local_block_rank_from_separated_slices
end
end RectangularH3.Packet
