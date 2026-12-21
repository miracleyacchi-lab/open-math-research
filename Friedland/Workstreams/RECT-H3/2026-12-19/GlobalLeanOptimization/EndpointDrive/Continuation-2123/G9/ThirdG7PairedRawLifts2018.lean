import ThirdG7PairedSlotData2018

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I J P : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P]
  [DecidableEq P] {m u v : ℕ}

structure G7PairedRawLift (d : MvPolynomial (Fin m) K) (I J : Type*) (k : ℕ) where
  D : MvPolynomial (Fin (m+k)) K
  G : Localization.Away d →+* Localization.Away D
  x : I → Localization.Away D
  y : J → Localization.Away D

/-- Complete a coded effective donor pair to the original raw
row and column labels. Exactly the original complementary labels are
appended, and all previously selected path coordinates are preserved. -/
theorem g7_raw_pair_append
    (d : MvPolynomial (Fin m) K) (N : Matrix I J (Localization.Away d))
    (r : P ↪ I) (c : P ↪ J) (hn : IsUnit (N.submatrix r c).det)
    (X Y : P → Localization.Away d)
    (ex : {i // i ∉ Set.range r} ≃ Fin u) (ey : {j // j ∉ Set.range c} ≃ Fin v) :
    ∃ L : G7PairedRawLift d I J (u+v),
      ∀ (z : Fin m → K) (hd : eval z d ≠ 0) (x : I → K) (y : J → K),
        (fun i => g7PathEval d z hd (X i)) = donorFirstCoords (N.map (g7PathEval d z hd)) c x →
        (fun i => g7PathEval d z hd (Y i)) = donorSecondCoords (N.map (g7PathEval d z hd)) r c y →
        ∃ (s : Fin (u+v) → K) (h : eval (Fin.addCases z s) L.D ≠ 0),
          let f : Localization.Away L.D →ₐ[K] K :=
            @g7PathEval K _ (m+(u+v)) L.D (Fin.addCases z s) h
          f ∘ L.x = x ∧ f ∘ L.y = y ∧
          ∀ w : Localization.Away d, f (L.G w) = g7PathEval d z hd w := by
  classical
  let k := u+v
  let d' := rename (Fin.castAdd k) d
  let g := g7AppendPathMap d k
  let A := N.map g
  let pVar (i : Fin k) : Localization.Away d' :=
    algebraMap (MvPolynomial (Fin (m+k)) K) (Localization.Away d')
      (MvPolynomial.X (Fin.natAdd m i))
  let wx (i : {i // i ∉ Set.range r}) := pVar (Fin.castAdd v (ex i))
  let wy (i : {i // i ∉ Set.range c}) := pVar (Fin.natAdd u (ey i))
  let x' := g7RationalRepresentativeFill d' (A.submatrix id c)ᵀ r (g ∘ X) wx
  let y' := g7RationalRepresentativeFill d' (A.submatrix r id) c
    ((A.submatrix r c) *ᵥ (g ∘ Y)) wy
  refine ⟨⟨d',g,x',y'⟩,?_⟩
  intro z hd x y hx hy
  let sx := fun i : Fin u => x (ex.symm i).val
  let sy := fun i : Fin v => y (ey.symm i).val
  let s : Fin k → K := Fin.addCases sx sy
  have ha : eval (Fin.addCases z s) d' ≠ 0 := by
    change eval (Fin.addCases z s) (rename (Fin.castAdd k) d) ≠ 0
    rwa [g7_append_old_parameters]
  let f := g7PathEval d' (Fin.addCases z s) ha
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
  refine ⟨s,ha,?_,?_,hg⟩
  · apply g7_rational_representative_readback d' _ ha _ _ hNx _ _ _ hwx
    change ((A.map f).submatrix id c)ᵀ *ᵥ x = fun i => f (g (X i))
    rw [hM, Matrix.mulVec_transpose]
    exact hx.symm.trans (funext fun i => (hg (X i)).symm)
  · apply g7_rational_representative_readback d' _ ha _ _ hN _ _ _ hwy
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

#print axioms g7_raw_pair_append
end RectangularH3.ThirdG9
