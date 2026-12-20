import PolesHitGuardExplicit

namespace RectangularH3.FiveCorePoles
open Matrix
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [CharZero K]

def polesPlaneAxes (t : Fin 3) : Fin 3 × Fin 3 :=
  if t.val=0 then (1,2) else if t.val=1 then (0,2) else (0,1)

def polesPlaneFrame (t : Fin 3) (j : Fin 2) : Fin 3 → K :=
  if j.val=0 then polesAxis (polesPlaneAxes t).1 + polesAxis (polesPlaneAxes t).2
  else polesAxis (polesPlaneAxes t).1 - polesAxis (polesPlaneAxes t).2

/-- Any single actual vector outside the omitted-coordinate plane
gives the hit or off-hit guard with the two original target columns. -/
theorem poles_plane_guard (t : Fin 3) (z : Fin 3 → K) (hz : z t ≠ 0) :
    Submodule.span K ({polesPlaneFrame t 0,polesPlaneFrame t 1,z} :
      Set (Fin 3 → K))=⊤ := by
  classical
  let A : Matrix (Fin 3) (Fin 3) K := fun i j =>
    if j=0 then polesPlaneFrame t 0 i else
      if j=1 then polesPlaneFrame t 1 i else z i
  have hd : A.det ≠ 0 := by
    have two : (2 : K) ≠ 0 := by norm_num
    have ntwo : (-2 : K) ≠ 0 := neg_ne_zero.mpr two
    fin_cases t
    · have he : A.det = (-2 : K) * z 0 := by
        rw [Matrix.det_fin_three]
        simp [A,polesPlaneFrame,polesPlaneAxes,polesAxis]; ring
      rw [he]
      exact mul_ne_zero ntwo hz
    · have he : A.det = (2 : K) * z 1 := by
        rw [Matrix.det_fin_three]
        simp [A,polesPlaneFrame,polesPlaneAxes,polesAxis]; ring
      rw [he]
      exact mul_ne_zero two hz
    · have he : A.det = (-2 : K) * z 2 := by
        rw [Matrix.det_fin_three]
        simp [A,polesPlaneFrame,polesPlaneAxes,polesAxis]; ring
      rw [he]
      exact mul_ne_zero ntwo hz
  have hsur : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  have hr : Set.range A.col =
      ({polesPlaneFrame t 0,polesPlaneFrame t 1,z} : Set (Fin 3 → K)) := by
    ext x
    have c0 : A.col 0 = polesPlaneFrame t 0 := by funext i; change A i 0 = _; simp [A]
    have c1 : A.col 1 = polesPlaneFrame t 1 := by funext i; change A i 1 = _; simp [A]
    have c2 : A.col 2 = z := by funext i; change A i 2 = _; simp [A]
    constructor
    · intro hx
      obtain ⟨j,rfl⟩ := hx
      fin_cases j <;> simp [c0,c1,c2]
    · intro hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl
      · exact ⟨0,c0⟩
      · exact ⟨1,c1⟩
      · exact ⟨2,c2⟩
  rw [←hr,← Matrix.range_mulVecLin]
  exact LinearMap.range_eq_top.mpr hsur

/-- The literal omitted coordinate is zero exactly on the original
hit roster; thus the off-hit guard does not come from a new matrix. -/
def polesPhysicalH (n m u v : ℕ) : Fin 3 → K := fun t =>
  let p := polesHitPoint n m u v
  if t.val=0 then (p.1:K) else if t.val=1 then (p.2.1:K) else (p.2.2:K)

theorem poles_physical_off_guard {n m u v : ℕ} {t : Fin 3}
    (hoff : ¬polesHit n m u v t) :
    Submodule.span K ({polesPlaneFrame t 0,polesPlaneFrame t 1,polesPhysicalH n m u v} :
      Set (Fin 3 → K))=⊤ := by
  apply poles_plane_guard
  fin_cases t <;> simpa [polesPhysicalH,polesHit] using hoff

def polesPhysicalCoefficient (n m u v : ℕ) (t : Fin 3) (i : Fin 2) : K :=
  let h : Fin 3 → K := polesPhysicalH n m u v
  let a := (polesPlaneAxes t).1
  let b := (polesPlaneAxes t).2
  if i.val = 0 then (h a + h b)/2 else (h a - h b)/2

theorem poles_physical_hit_readback {n m u v : ℕ} {t : Fin 3}
    (hit : polesHit n m u v t) :
    (polesPhysicalH n m u v : Fin 3 → K) =
      (polesPhysicalCoefficient n m u v t 0 : K) • polesPlaneFrame t 0 +
      (polesPhysicalCoefficient n m u v t 1 : K) • polesPlaneFrame t 1 := by
  funext j
  fin_cases t <;> fin_cases j <;>
    simp [polesPhysicalCoefficient,polesPlaneFrame,polesPlaneAxes,polesPhysicalH,
      polesAxis,polesHit] at hit ⊢ <;> first | exact_mod_cast hit | ring

#print axioms poles_physical_hit_readback
#print axioms poles_plane_guard
#print axioms poles_physical_off_guard
end RectangularH3.FiveCorePoles
