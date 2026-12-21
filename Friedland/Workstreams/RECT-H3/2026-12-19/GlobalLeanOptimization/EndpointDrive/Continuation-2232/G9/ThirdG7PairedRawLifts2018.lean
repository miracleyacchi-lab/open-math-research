import ThirdG7PairedRawModel2232

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I J P : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P]
  [DecidableEq P] {m u v : ℕ}

set_option maxHeartbeats 30000 in
theorem g7_raw_pair_model_read
    (d : MvPolynomial (Fin m) K) (N : Matrix I J (Localization.Away d))
    (r : P ↪ I) (c : P ↪ J) (hn : IsUnit (N.submatrix r c).det)
    (X Y : P → Localization.Away d)
    (ex : {i // i ∉ Set.range r} ≃ Fin u) (ey : {j // j ∉ Set.range c} ≃ Fin v)
    (z : Fin m → K) (hd : eval z d ≠ 0) (x : I → K) (y : J → K)
    (hR : G7RawPairAt d N r c X Y z hd x y) :
    G7PairedRawLiftResult d (g7RawPairLiftModel d N r c X Y ex ey) z hd x y := by
  classical
  let k := u+v
  let d' := rename (Fin.castAdd k) d
  let g : Localization.Away d →+* Localization.Away d' := g7AppendPathMap d k
  let A : Matrix I J (Localization.Away d') := N.map g
  let pVar (i : Fin k) : Localization.Away d' :=
    algebraMap (MvPolynomial (Fin (m+k)) K) (Localization.Away d')
      (MvPolynomial.X (Fin.natAdd m i))
  let wx (i : {i // i ∉ Set.range r}) := pVar (Fin.castAdd v (ex i))
  let wy (i : {i // i ∉ Set.range c}) := pVar (Fin.natAdd u (ey i))
  let f₀ : Localization.Away d →ₐ[K] K := @g7PathEval K _ m d z hd
  have hx : f₀ ∘ X = donorFirstCoords (N.map f₀) c x := hR.1
  have hy : f₀ ∘ Y = donorSecondCoords (N.map f₀) r c y := hR.2
  let sx : Fin u → K := fun i => x (ex.symm i).val
  let sy : Fin v → K := fun i => y (ey.symm i).val
  let s : Fin k → K := Fin.addCases sx sy
  let t : Fin (m+k) → K := Fin.addCases z s
  have hDomain : eval t d' = eval z d := g7_append_old_parameters z s d
  have ha : eval t d' ≠ 0 := fun h => hd (hDomain.symm.trans h)
  let f : Localization.Away d' →ₐ[K] K := @g7PathEval K _ (m+k) d' t ha
  have hg (w : Localization.Away d) : f (g w) = g7PathEval d z hd w :=
    g7_append_path_specialization d z s hd w
  have hM : A.map f = N.map (g7PathEval d z hd) := by
    ext i j
    exact hg (N i j)
  have hN : IsUnit (A.submatrix r c).det := by
    change IsUnit (g.mapMatrix (N.submatrix r c)).det
    rw [← g.map_det]
    exact hn.map g
  have hNx : IsUnit (((A.submatrix id c)ᵀ).submatrix id r).det := by
    change IsUnit ((A.submatrix r c)ᵀ).det
    rwa [Matrix.det_transpose]
  have hwx (i : {i // i ∉ Set.range r}) : f (wx i) = x i.val := by
    change f (pVar (Fin.castAdd v (ex i))) = _
    exact (g7_append_new_slot_value d z s hd _).trans (by simp [s,sx])
  have hwy (i : {i // i ∉ Set.range c}) : f (wy i) = y i.val := by
    change f (pVar (Fin.natAdd u (ey i))) = _
    exact (g7_append_new_slot_value d z s hd _).trans (by simp [s,sy])
  let Ax : Matrix P I (Localization.Away d') := (A.submatrix id c)ᵀ
  let Ay : Matrix P J (Localization.Away d') := A.submatrix r id
  let vx : P → Localization.Away d' := g ∘ X
  let vy : P → Localization.Away d' := (A.submatrix r c) *ᵥ (g ∘ Y)
  have hxVec : Ax.map f *ᵥ x = fun i => f (vx i) := by
    change ((A.map f).submatrix id c)ᵀ *ᵥ x = fun i => f (g (X i))
    rw [hM, Matrix.mulVec_transpose]
    exact hx.symm.trans (funext fun i => (hg (X i)).symm)
  have hyVec : Ay.map f *ᵥ y = fun i => f (vy i) := by
    have hY : (fun i => f (g (Y i))) =
        donorSecondCoords (N.map f₀) r c y :=
      (funext fun i => hg (Y i)).trans hy
    have hF : IsUnit (((N.map f₀).submatrix r c).det) := by
      rw [← hM]
      change IsUnit (f.mapMatrix (A.submatrix r c)).det
      rw [← f.map_det]
      exact hN.map f
    have hT : (fun i => f (vy i)) =
        ((A.map f).submatrix r c) *ᵥ (fun i => f (g (Y i))) :=
      funext fun i => RingHom.map_mulVec f.toRingHom _ _ i
    change (A.map f).submatrix r id *ᵥ y = _
    rw [hT,hM,hY,donorSecondCoords, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hF, Matrix.one_mulVec]
  have hLeft : (fun i => f (g7RationalRepresentativeFill d' Ax r vx wx i)) = x :=
    g7_rational_representative_readback d' t ha Ax r hNx vx wx x hwx hxVec
  have hRight : (fun i => f (g7RationalRepresentativeFill d' Ay c vy wy i)) = y :=
    g7_rational_representative_readback d' t ha Ay c hN vy wy y hwy hyVec
  change G7PairedRawLiftResult d ⟨d',g,
    g7RationalRepresentativeFill d' Ax r vx wx,
    g7RationalRepresentativeFill d' Ay c vy wy⟩ z hd x y
  exact ⟨t,ha,hLeft,hRight,hg⟩

/-- Complete a coded effective donor pair to the actual original
labels, exactly using both original complement slot lists. -/
theorem g7_raw_pair_append
    (d : MvPolynomial (Fin m) K) (N : Matrix I J (Localization.Away d))
    (r : P ↪ I) (c : P ↪ J) (hn : IsUnit (N.submatrix r c).det)
    (X Y : P → Localization.Away d)
    (ex : {i // i ∉ Set.range r} ≃ Fin u) (ey : {j // j ∉ Set.range c} ≃ Fin v) :
    ∃ L : G7PairedRawLift d I J (u+v),
      ∀ (z : Fin m → K) (hd : eval z d ≠ 0) (x : I → K) (y : J → K),
        G7RawPairAt d N r c X Y z hd x y → G7PairedRawLiftResult d L z hd x y := by
  refine ⟨g7RawPairLiftModel d N r c X Y ex ey,?_⟩
  intro z hd x y hR
  exact g7_raw_pair_model_read d N r c hn X Y ex ey z hd x y hR

#print axioms g7_raw_pair_model_read
#print axioms g7_raw_pair_append
end RectangularH3.ThirdG9
