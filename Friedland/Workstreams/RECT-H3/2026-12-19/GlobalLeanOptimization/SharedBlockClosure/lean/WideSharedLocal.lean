import WideSharedBlockAssembly

namespace RectangularH3.Packet
open Filter Topology Matrix
noncomputable section
variable {a b c r : ℕ} {G J : Type*} [Fintype J]

variable (cls : Fin c → G) (g : G) (R : J → WideRow r a b c)

def blockBox (u : Coords a) (v : Coords b) (w : Coords c) :
    WideBlockIndex cls g a b → ℂ := fun p => box u v w (p.1,p.2.1,p.2.2.val)

def wideBlockSpace (x : ListOf r a) (y : ListOf r b) :
    Submodule ℂ (WideBlockIndex cls g a b → ℂ) := LinearMap.range (wideBlock cls g R x y).mulVecLin

private theorem blockBox_x_sub (u v : Coords a) (w : Coords b) (z : Coords c) :
    blockBox cls g (u-v) w z = blockBox cls g u w z - blockBox cls g v w z := by
  ext p
  simp [blockBox,box_sub]

private theorem blockBox_x_smul (u : Coords a) (w : Coords b) (z : Coords c) (t : ℂ) :
    blockBox cls g (t • u) w z = t • blockBox cls g u w z := by
  ext p
  simp [blockBox,box_smul]

private theorem blockBox_y_sub (u : Coords a) (v w : Coords b) (z : Coords c) :
    blockBox cls g u (v-w) z = blockBox cls g u v z - blockBox cls g u w z := by
  ext p
  simp [blockBox,box,Pi.sub_apply]
  ring

private theorem blockBox_y_smul (u : Coords a) (w : Coords b) (z : Coords c) (t : ℂ) :
    blockBox cls g u (t • w) z = t • blockBox cls g u w z := by
  ext p
  simp [blockBox,box,Pi.smul_apply,smul_eq_mul]
  ring

private theorem blockBox_z_add (u : Coords a) (w : Coords b) (z z' : Coords c) :
    blockBox cls g u w (z+z') = blockBox cls g u w z + blockBox cls g u w z' := by
  ext p
  simp [blockBox,box,Pi.add_apply]
  ring

private theorem blockBox_tendsto {u : ℂ → Coords a} {v : ℂ → Coords b} {u₀ v₀}
    (hu : Tendsto u (𝓝[≠] 0) (𝓝 u₀)) (hv : Tendsto v (𝓝[≠] 0) (𝓝 v₀)) (z : Coords c) :
    Tendsto (fun t => blockBox cls g (u t) (v t) z) (𝓝[≠] 0) (𝓝 (blockBox cls g u₀ v₀ z)) := by
  apply tendsto_pi_nhds.mpr
  intro p
  exact (tendsto_pi_nhds.mp hu p.1).mul ((tendsto_pi_nhds.mp hv p.2.1).mul tendsto_const_nhds)

theorem wide_column_mem (x : ListOf r a) (y : ListOf r b) {K : WideRow r a b c}
    (hK : ∃ j, R j = K) :
    blockBox cls g (valAt x K.1.1) (valAt y K.1.2) K.2 ∈ wideBlockSpace cls g R x y := by
  classical
  obtain ⟨j,rfl⟩ := hK
  refine ⟨Pi.single j 1, ?_⟩
  ext p
  change (wideBlock cls g R x y).mulVec (Pi.single j 1) p = _
  rw [Matrix.mulVec_apply_eq_sum]
  simp [wideBlock,blockBox,Pi.single_apply,mul_ite,eq_comm]

theorem wide_owner_middle_mem (x : ListOf r a) (y : ListOf r b)
    (i : Fin r) (z : Coords c) (v : Coords b)
    (hK : ∀ j : Fin b, ∃ k, R k = ((.inl i,.inr j),z)) :
    blockBox cls g (x i) v z ∈ wideBlockSpace cls g R x y := by
  classical
  have h := (wideBlockSpace cls g R x y).sum_mem (t := Finset.univ) (fun j _ =>
    (wideBlockSpace cls g R x y).smul_mem (v j) (wide_column_mem cls g R x y (hK j)))
  convert h using 1
  ext p
  simp only [blockBox,box,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,valAt,Sum.elim_inl,Sum.elim_inr,axis]
  rw [Finset.sum_eq_single p.2.1]
  · simp; ring
  · intro j _ hj; simp [hj]
  · simp

theorem wide_owner_first_mem (x : ListOf r a) (y : ListOf r b)
    (i : Fin r) (z : Coords c) (v : Coords a)
    (hK : ∀ j : Fin a, ∃ k, R k = ((.inr j,.inl i),z)) :
    blockBox cls g v (y i) z ∈ wideBlockSpace cls g R x y := by
  classical
  have h := (wideBlockSpace cls g R x y).sum_mem (t := Finset.univ) (fun j _ =>
    (wideBlockSpace cls g R x y).smul_mem (v j) (wide_column_mem cls g R x y (hK j)))
  convert h using 1
  ext p
  simp only [blockBox,box,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,valAt,Sum.elim_inl,Sum.elim_inr,axis]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro j _ hj; simp [hj]
  · simp

/-- The physical two-block proof may use a private auxiliary path. It
proves the rank of the same fixed selected recipe at a legitimate point. -/
theorem wide_block_rank_of_local_limit (x : ℂ → ListOf r a) (y : ℂ → ListOf r b)
    (h : limitRows (fun t => wideBlockSpace cls g R (x t) (y t)) = ⊤) :
    ∃ u v, Function.Surjective (wideBlock cls g R u v).mulVec := by
  classical
  obtain ⟨t,_,ht⟩ := exists_top h
  exact ⟨x t,y t,LinearMap.range_eq_top.mp ht⟩

/-- Both separated O1 rows live in the limits of the selected columns of
this very block.  We explicitly require the two selected cross columns
and the full owner arm columns used for their subtraction. -/
theorem wide_block_shared_separates
    (x : ℂ → ListOf r a) (y : ℂ → ListOf r b)
    (x₀ : ListOf r a) (y₀ : ListOf r b) (p q : Coords c)
    (i j α β : Fin r)
    (hx : ∀ k, Tendsto (fun t => x t k) (𝓝[≠] 0) (𝓝 (x₀ k)))
    (hy : ∀ k, Tendsto (fun t => y t k) (𝓝[≠] 0) (𝓝 (y₀ k)))
    (hα : x₀ i = x₀ α) (hβ : y₀ i = y₀ β)
    (hij : ∃ k, R k = ((.inl i,.inl j),p+q))
    (hji : ∃ k, R k = ((.inl j,.inl i),p+q))
    (hm : ∀ l : Fin b, ∃ k, R k = ((.inl α,.inr l),p))
    (hf : ∀ l : Fin a, ∃ k, R k = ((.inr l,.inl β),q)) :
    let S := limitRows (fun t => wideBlockSpace cls g R (x t) (y t))
    blockBox cls g (x₀ i) (y₀ j) q ∈ S ∧ blockBox cls g (x₀ j) (y₀ i) p ∈ S := by
  dsimp only
  constructor
  · refine ⟨fun t => blockBox cls g (x t i) (y t j) (p+q) - blockBox cls g (x t α) (y t j) p,
      ?_, Eventually.of_forall fun t => ?_⟩
    · simpa [blockBox_z_add,hα,add_sub_cancel_left]
        using (blockBox_tendsto cls g (hx i) (hy j) (p+q)).sub (blockBox_tendsto cls g (hx α) (hy j) p)
    · exact (wideBlockSpace cls g R (x t) (y t)).sub_mem
        (wide_column_mem cls g R (x t) (y t) hij) (wide_owner_middle_mem cls g R (x t) (y t) α p _ hm)
  · refine ⟨fun t => blockBox cls g (x t j) (y t i) (p+q) - blockBox cls g (x t j) (y t β) q,
      ?_, Eventually.of_forall fun t => ?_⟩
    · simpa [blockBox_z_add,hβ,add_sub_cancel_right]
        using (blockBox_tendsto cls g (hx j) (hy i) (p+q)).sub (blockBox_tendsto cls g (hx j) (hy β) q)
    · exact (wideBlockSpace cls g R (x t) (y t)).sub_mem
        (wide_column_mem cls g R (x t) (y t) hji) (wide_owner_first_mem cls g R (x t) (y t) β q _ hf)

/-- Every ordinary row of the indicated first-side form is normalized in
the same chosen block after the shared specialization. -/
theorem wide_block_normalized_first
    (x : ℂ → ListOf r a) (y : ℂ → ListOf r b) (p : Coords c)
    (i α : Fin r) (u : Coords a) (v : ℂ → Coords b) (v₀ : Coords b)
    (haff : ∀ t, x t i - x t α = t • u)
    (hv : Tendsto v (𝓝[≠] 0) (𝓝 v₀))
    (hOrd : ∀ᶠ t in 𝓝[≠] (0 : ℂ), blockBox cls g (x t i) (v t) p ∈ wideBlockSpace cls g R (x t) (y t))
    (hm : ∀ l : Fin b, ∃ k, R k = ((.inl α,.inr l),p)) :
    blockBox cls g u v₀ p ∈ limitRows (fun t => wideBlockSpace cls g R (x t) (y t)) := by
  refine ⟨fun t => blockBox cls g u (v t) p, blockBox_tendsto cls g tendsto_const_nhds hv _, ?_⟩
  refine (hOrd.and punctured_ne_zero).mono fun t ⟨h,hn⟩ => ?_
  let S := wideBlockSpace cls g R (x t) (y t)
  have hd : blockBox cls g (x t i) (v t) p-blockBox cls g (x t α) (v t) p ∈ S :=
    S.sub_mem h (wide_owner_middle_mem cls g R (x t) (y t) α p _ hm)
  rw [← blockBox_x_sub,haff,blockBox_x_smul] at hd
  simpa only [inv_smul_smul₀ hn] using S.smul_mem t⁻¹ hd

/-- Same argument for the transposed half; no change of the physical
configuration or independent resampling is used. -/
theorem wide_block_normalized_second
    (x : ℂ → ListOf r a) (y : ℂ → ListOf r b) (p : Coords c)
    (i β : Fin r) (v : Coords b) (u : ℂ → Coords a) (u₀ : Coords a)
    (haff : ∀ t, y t i - y t β = t • v)
    (hu : Tendsto u (𝓝[≠] 0) (𝓝 u₀))
    (hOrd : ∀ᶠ t in 𝓝[≠] (0 : ℂ), blockBox cls g (u t) (y t i) p ∈ wideBlockSpace cls g R (x t) (y t))
    (hf : ∀ l : Fin a, ∃ k, R k = ((.inr l,.inl β),p)) :
    blockBox cls g u₀ v p ∈ limitRows (fun t => wideBlockSpace cls g R (x t) (y t)) := by
  refine ⟨fun t => blockBox cls g (u t) v p, blockBox_tendsto cls g hu tendsto_const_nhds _, ?_⟩
  refine (hOrd.and punctured_ne_zero).mono fun t ⟨h,hn⟩ => ?_
  let S := wideBlockSpace cls g R (x t) (y t)
  have hd : blockBox cls g (u t) (y t i) p-blockBox cls g (u t) (y t β) p ∈ S :=
    S.sub_mem h (wide_owner_first_mem cls g R (x t) (y t) β p _ hf)
  rw [← blockBox_y_sub,haff,blockBox_y_smul] at hd
  simpa only [inv_smul_smul₀ hn] using S.smul_mem t⁻¹ hd

#print axioms wide_block_rank_of_local_limit
#print axioms wide_block_shared_separates
#print axioms wide_block_normalized_first
#print axioms wide_block_normalized_second
end
end RectangularH3.Packet
