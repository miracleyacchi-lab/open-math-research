import ThirdG7PairedRawLifts2018

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I : Type*} [Field K] [Fintype I] {m p q : ℕ}

/-- The two removed original centre components use exactly p+q slots.
Read back the actual effective factors over the same prefix whose two
zero-pivot representatives have already been parametrized. -/
theorem g7_centre_pair_append
    (d : MvPolynomial (Fin m) K)
    (U : Matrix I (Fin p) (Localization.Away d))
    (V : Matrix (Fin q) I (Localization.Away d))
    (X Y : I → Localization.Away d)
    (l : Fin p → I) (r : Fin q → I) :
    ∃ L : G7PairedRawLift d I I (p+q),
      ∀ (z : Fin m → K) (hd : eval z d ≠ 0) (x y : I → K)
        (hl : (((U.map (g7PathEval d z hd)).submatrix l id).det) ≠ 0)
        (hr : ((((V.map (g7PathEval d z hd))ᵀ).submatrix r id).det) ≠ 0)
        (hVU : V.map (g7PathEval d z hd) * U.map (g7PathEval d z hd) = 0)
        (hUV : (U.map (g7PathEval d z hd))ᵀ * (V.map (g7PathEval d z hd))ᵀ = 0)
        (hx : V.map (g7PathEval d z hd) *ᵥ x = 0)
        (hy : (U.map (g7PathEval d z hd))ᵀ *ᵥ y = 0),
        (fun i => g7PathEval d z hd (X i)) =
          (g7FirstActualResidue (U.map (g7PathEval d z hd)) (V.map (g7PathEval d z hd))
            l hl hVU x hx).val →
        (fun i => g7PathEval d z hd (Y i)) =
          (g7FirstActualResidue (V.map (g7PathEval d z hd))ᵀ
            (U.map (g7PathEval d z hd))ᵀ r hr hUV y hy).val →
        ∃ (s : Fin (p+q) → K) (h : eval (Fin.addCases z s) L.D ≠ 0),
          let f : Localization.Away L.D →ₐ[K] K :=
            @g7PathEval K _ (m+(p+q)) L.D (Fin.addCases z s) h
          f ∘ L.x = x ∧ f ∘ L.y = y ∧
          ∀ w : Localization.Away d, f (L.G w) = g7PathEval d z hd w := by
  classical
  let k := p+q
  let d' := rename (Fin.castAdd k) d
  let g := g7AppendPathMap d k
  let pVar (i : Fin k) : Localization.Away d' :=
    algebraMap (MvPolynomial (Fin (m+k)) K) (Localization.Away d')
      (MvPolynomial.X (Fin.natAdd m i))
  let px : Fin p → Localization.Away d' := fun i => pVar (Fin.castAdd q i)
  let py : Fin q → Localization.Away d' := fun j => pVar (Fin.natAdd p j)
  let xt : I → Localization.Away d' := (g ∘ X) + U.map g *ᵥ px
  let yt : I → Localization.Away d' := (g ∘ Y) + (V.map g)ᵀ *ᵥ py
  refine ⟨⟨d',g,xt,yt⟩,?_⟩
  intro z hd x y hl hr hVU hUV hx hy hX hY
  let f₀ := g7PathEval d z hd
  let Lx := actualCentreLiftCoords (U.map f₀) l x
  let Ly := actualCentreLiftCoords (V.map f₀)ᵀ r y
  let s : Fin k → K := Fin.addCases Lx Ly
  have ha : eval (Fin.addCases z s) d' ≠ 0 := by
    change eval (Fin.addCases z s) (rename (Fin.castAdd k) d) ≠ 0
    rwa [g7_append_old_parameters]
  let f := g7PathEval d' (Fin.addCases z s) ha
  have hg (w : Localization.Away d) : f (g w) = f₀ w :=
    g7_append_path_specialization d z s hd w
  have hpX : (fun i => f (px i)) = Lx := by
    funext i
    exact (g7_append_new_slot_value d z s hd _).trans (Fin.addCases_left i)
  have hpY : (fun i => f (py i)) = Ly := by
    funext i
    exact (g7_append_new_slot_value d z s hd _).trans (Fin.addCases_right i)
  have hUM : (U.map g).map f = U.map f₀ := by ext i j; exact hg (U i j)
  have hVM : ((V.map g)ᵀ).map f = (V.map f₀)ᵀ := by ext i j; exact hg (V j i)
  refine ⟨s,ha,?_,?_,hg⟩
  · have hLift : (fun i => f ((U.map g *ᵥ px) i)) = U.map f₀ *ᵥ Lx := by
      rw [← hUM, ← hpX]
      exact funext fun i => RingHom.map_mulVec f.toRingHom _ _ i
    have hX' : (fun i => f (g (X i))) = x - U.map f₀ *ᵥ Lx :=
      (funext fun i => hg (X i)).trans hX
    change (fun i => f (g (X i) + (U.map g *ᵥ px) i)) = x
    simp only [map_add, ← Pi.add_def, hLift,hX',sub_add_cancel]
  · have hLift : (fun i => f (((V.map g)ᵀ *ᵥ py) i)) = (V.map f₀)ᵀ *ᵥ Ly := by
      rw [← hVM, ← hpY]
      exact funext fun i => RingHom.map_mulVec f.toRingHom _ _ i
    have hY' : (fun i => f (g (Y i))) = y - (V.map f₀)ᵀ *ᵥ Ly :=
      (funext fun i => hg (Y i)).trans hY
    change (fun i => f (g (Y i) + ((V.map g)ᵀ *ᵥ py) i)) = y
    simp only [map_add, ← Pi.add_def, hLift,hY',sub_add_cancel]

#print axioms g7_centre_pair_append
end RectangularH3.ThirdG9
