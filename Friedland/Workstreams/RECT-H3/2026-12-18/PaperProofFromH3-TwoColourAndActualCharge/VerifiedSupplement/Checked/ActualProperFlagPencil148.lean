import ActualProperFlagLocal148

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
noncomputable section
variable {r a b c : ℕ}

/-- Maximal-support conormal pencil: for each genuine conormal T',
T'(ker T) lies in the support of T. This uses the literal rank pencil at
the same marks. -/
theorem actualSupportPencil148 (z : Marks r a b c → ℂ)
    (T U : TensorIndex a b c → ℂ) (hT : IsConormal133 z T) (hU : IsConormal133 z U)
    (hmax : ∀ V : TensorIndex a b c → ℂ, IsConormal133 z V →
      (supportMatrix144 V).rank ≤ (supportMatrix144 T).rank)
    (e : Fin c → ℂ) (he : (supportMatrix144 T).mulVec e = 0) :
    (supportMatrix144 U).mulVec e ∈ LinearMap.range (supportMatrix144 T).mulVecLin := by
  let M : Matrix (Fin a × Fin b) (Fin c) (MvPolynomial Unit ℂ) :=
    fun i j => C (supportMatrix144 T i j) + X () * C (supportMatrix144 U i j)
  have hM (s : Unit → ℂ) : M.map (eval s) = supportMatrix144 (T + s () • U) := by
    ext i j
    obtain ⟨p,q⟩ := i
    simp [M,Matrix.map,supportMatrix144]
  have hz : M.map (eval (0 : Unit → ℂ)) = supportMatrix144 T := by rw [hM]; simp
  have hm (s : Unit → ℂ) : Gale.rankC (M.map (eval s)) ≤
      Gale.rankC (M.map (eval (0 : Unit → ℂ))) := by
    change (M.map (eval s)).rank ≤ (M.map (eval (0 : Unit → ℂ))).rank
    rw [hz,hM]
    apply hmax
    let A := ((rawJac r a b c)ᵀ.map (eval z)).mulVecLin
    have hhT : A T = 0 := hT
    have hhU : A U = 0 := hU
    change A (T + s () • U) = 0
    rw [map_add,map_smul,hhT,hhU,smul_zero,add_zero]
  have hed : (M.map (pderiv ())).map (eval (0 : Unit → ℂ)) = supportMatrix144 U := by
    ext i j
    simp [M,Matrix.map]
  have hh := jet_range28 M (0 : Unit → ℂ) hm () e (by rwa [hz])
  simpa only [hed,hz] using hh

#print axioms actualSupportPencil148
end
end RectangularH3.FortyEight.Mixed
