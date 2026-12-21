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
  trace "entered raw model read"
  let k := u+v
  let d' := rename (Fin.castAdd k) d
  let g := g7AppendPathMap d k
  let A := N.map g
  let pVar (i : Fin k) : Localization.Away d' :=
    algebraMap (MvPolynomial (Fin (m+k)) K) (Localization.Away d')
      (MvPolynomial.X (Fin.natAdd m i))
  let wx (i : {i // i ∉ Set.range r}) := pVar (Fin.castAdd v (ex i))
  let wy (i : {i // i ∉ Set.range c}) := pVar (Fin.natAdd u (ey i))
  trace "raw variables built"
  obtain ⟨hx,hy⟩ := hR
  let sx := fun i : Fin u => x (ex.symm i).val
  let sy := fun i : Fin v => y (ey.symm i).val
  let s : Fin k → K := Fin.addCases sx sy
  have ha : eval (Fin.addCases z s) d' ≠ 0 := by
    change eval (Fin.addCases z s) (rename (Fin.castAdd k) d) ≠ 0
    rwa [g7_append_old_parameters]
  let f := g7PathEval d' (Fin.addCases z s) ha
  trace "raw evaluator built"
  have hg (w : Localization.Away d) : f (g w) = g7PathEval d z hd w :=
    g7_append_path_specialization d z s hd w
  have hM : A.map f = N.map (g7PathEval d z hd) := by
    ext i j
    exact hg (N i j)
  trace "old matrix transported"
  have hN : IsUnit (A.submatrix r c).det := by
    change IsUnit (g.mapMatrix (N.submatrix r c)).det
    rw [← g.map_det]
    exact hn.map g
  have hNx : IsUnit (((A.submatrix id c)ᵀ).submatrix id r).det := by
    change IsUnit ((A.submatrix r c)ᵀ).det
    rwa [Matrix.det_transpose]
  trace "pivot ownership transported"
  have hwx (i : {i // i ∉ Set.range r}) : f (wx i) = x i.val := by
    change f (pVar (Fin.castAdd v (ex i))) = _
    exact (g7_append_new_slot_value d z s hd _).trans (by simp [s,sx])
  have hwy (i : {i // i ∉ Set.range c}) : f (wy i) = y i.val := by
    change f (pVar (Fin.natAdd u (ey i))) = _
    exact (g7_append_new_slot_value d z s hd _).trans (by simp [s,sy])
  trace "raw slots read back"
  change G7PairedRawLiftResult d ⟨d',g,
    g7RationalRepresentativeFill d' (A.submatrix id c)ᵀ r (g ∘ X) wx,
    g7RationalRepresentativeFill d' (A.submatrix r id) c
      ((A.submatrix r c) *ᵥ (g ∘ Y)) wy⟩ z hd x y
  trace "raw result forced"
  refine ⟨Fin.addCases z s,ha,?_,?_,hg⟩
  · trace "applying raw representative"
    apply g7_rational_representative_readback d' _ ha _ _ hNx _ _ _ hwx
    change ((A.map f).submatrix id c)ᵀ *ᵥ x = fun i => f (g (X i))
    rw [hM, Matrix.mulVec_transpose]
    exact hx.symm.trans (funext fun i => (hg (X i)).symm)
  · trace "applying raw representative"
    apply g7_rational_representative_readback d' _ ha _ _ hN _ _ _ hwy
    have hY : (fun i => f (g (Y i))) =
        donorSecondCoords (N.map (g7PathEval d z hd)) r c y :=
      (funext fun i => hg (Y i)).trans hy
    have hF : IsUnit (((N.map (g7PathEval d z hd)).submatrix r c).det) := by
      rw [← hM]
      change IsUnit (f.mapMatrix (A.submatrix r c)).det
      rw [← f.map_det]
      exact hN.map f
    have hT : (fun i => f (((A.submatrix r c) *ᵥ (g ∘ Y)) i)) =
        ((A.map f).submatrix r c) *ᵥ (fun i => f (g (Y i))) :=
      funext fun i => RingHom.map_mulVec f.toRingHom _ _ i
    change (A.map f).submatrix r id *ᵥ y = _
    rw [hT,hM,hY,donorSecondCoords, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hF, Matrix.one_mulVec]

#print axioms g7_raw_pair_model_read
end RectangularH3.ThirdG9
