import PacketFibre

/-!
# Complementary minors and unrestricted kernel coordinates

A full-map kernel in the packet proof is not a random independent
subspace. It is the row kernel of the actual YF. The chart below is
nonempty for every fixed full quotient F. Every choice of omitted
coordinates then has the required restriction isomorphism.
-/
namespace RectangularH3.Packet

open Matrix MvPolynomial

noncomputable section

variable {b m k d : ℕ}

def Spark (Y : Matrix (Fin m) (Fin k) ℂ) : Prop :=
  ∀ r : Fin k ↪ Fin m, IsUnit (Y.submatrix r id)

theorem spark_chart (m k : ℕ) :
    Chart (fun y : SlotsVar m k → ℂ => Spark (middleMatrix y)) := by
  refine Chart.all fun (r : Fin k ↪ Fin m) => ?_
  let M := (freeVars m k).submatrix r id
  have hM (y : SlotsVar m k → ℂ) :
      M.map (eval y) = (middleMatrix y).submatrix r id := by
    ext; simp [M,freeVars,middleMatrix]
  let y₀ : SlotsVar m k → ℂ := fun ij => if r ij.2 = ij.1 then 1 else 0
  have he : M.map (eval y₀) = 1 := by
    rw [hM]
    ext i j
    simp [middleMatrix,y₀,r.injective.eq_iff,Matrix.one_apply,eq_comm]
  have hs : Function.Surjective (M.map (eval y₀)).mulVec := by
    rw [he]
    exact fun v => ⟨v,Matrix.one_mulVec v⟩
  refine (chart_surjective M y₀ hs).mono fun y hy => ?_
  rw [hM] at hy
  exact Matrix.mulVec_surjective_iff_isUnit.mp hy

theorem raw_rank_chart (hm : m ≤ b) :
    Chart (fun y : SlotsVar m b → ℂ => Function.Surjective (middleMatrix y).mulVec) := by
  let y₀ : SlotsVar m b → ℂ := fun ij => if Fin.castLE hm ij.1 = ij.2 then 1 else 0
  have hM (y : SlotsVar m b → ℂ) : (freeVars m b).map (eval y) = middleMatrix y := by
    ext; simp [freeVars,middleMatrix]
  have hs : Function.Surjective ((freeVars m b).map (eval y₀)).mulVec := by
    rw [hM]
    intro v
    obtain ⟨w,hw⟩ := (Fin.castLE_injective hm).surjective_comp_right v
    refine ⟨w,?_⟩
    funext i
    simp [Matrix.mulVec_apply_eq_sum,middleMatrix,y₀,ite_mul]
    exact congrFun hw i
  exact (chart_surjective _ y₀ hs).mono fun y hy => by rwa [hM] at hy

/-- Raw independence and the full map's complementary minor conditions
are simultaneously realizable. This does not assume genericity. -/
theorem fresh_spark (F : Matrix (Fin b) (Fin k) ℂ) (hm : m ≤ b)
    (hf : ∃ L : Matrix (Fin k) (Fin b) ℂ, L * F = 1) :
    ∃ Y : Matrix (Fin m) (Fin b) ℂ, Function.Surjective Y.mulVec ∧ Spark (Y * F) := by
  have hp := pull_projected (0 : Matrix (Fin m) (Fin b) ℂ) 1 F
    (by rwa [Matrix.one_mul]) (A := Spark) (spark_chart m k)
  obtain ⟨t,hr,hs⟩ := ((raw_rank_chart hm).pair hp).ex
  rw [atFibre,Matrix.mul_one,zero_add] at hs
  exact ⟨_,hr,hs⟩

def inPart (e : Fin k ⊕ Fin d ≃ Fin m) : Fin k ↪ Fin m :=
  ⟨fun i => e (.inl i),fun _ _ h => Sum.inl.inj (e.injective h)⟩

def outPart (e : Fin k ⊕ Fin d ≃ Fin m) : Fin d ↪ Fin m :=
  ⟨fun i => e (.inr i),fun _ _ h => Sum.inr.inj (e.injective h)⟩

theorem split_vec (Y : Matrix (Fin m) (Fin k) ℂ) (e : Fin k ⊕ Fin d ≃ Fin m)
    (u : Fin m → ℂ) :
    vecMul u Y = vecMul (u ∘ inPart e) (Y.submatrix (inPart e) id)
              + vecMul (u ∘ outPart e) (Y.submatrix (outPart e) id) := by
  funext j
  change (∑ i, u i * Y i j) = _
  rw [← e.sum_comp,Fintype.sum_sum_type]
  rfl

/-- Exactly one full-map kernel vector has any assigned values on the
last d indices of any relabeling. Existence and uniqueness both hold. -/
theorem kernel_assignment (Y : Matrix (Fin m) (Fin k) ℂ) (hy : Spark Y)
    (e : Fin k ⊕ Fin d ≃ Fin m) (w : Fin d → ℂ) :
    ∃! u : Fin m → ℂ, vecMul u Y = 0 ∧ u ∘ outPart e = w := by
  let A := Y.submatrix (inPart e) id
  let D := Y.submatrix (outPart e) id
  have hA : IsUnit A := hy (inPart e)
  obtain ⟨v,hv⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hA (-vecMul w D)
  let u := Sum.elim v w ∘ e.symm
  have h₁ : u ∘ inPart e = v := funext fun i => congrArg (Sum.elim v w) (e.symm_apply_apply (.inl i))
  have h₂ : u ∘ outPart e = w := funext fun i => congrArg (Sum.elim v w) (e.symm_apply_apply (.inr i))
  refine ⟨u,⟨?_,h₂⟩,?_⟩
  · rw [split_vec Y e,h₁,h₂]
    change vecMul v A + vecMul w D = 0
    change vecMul v A = _ at hv
    rw [hv]
    exact neg_add_cancel _
  rintro t ⟨ht,he⟩
  rw [split_vec Y e,he] at ht
  have htv : t ∘ inPart e = v := by
    apply Matrix.vecMul_injective_iff_isUnit.mpr hA
    rw [hv]
    exact eq_neg_of_add_eq_zero_left ht
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl j => exact congrFun (htv.trans h₁.symm) j
  | inr j => exact congrFun (he.trans h₂.symm) j

end

#print axioms fresh_spark
#print axioms kernel_assignment

end RectangularH3.Packet
