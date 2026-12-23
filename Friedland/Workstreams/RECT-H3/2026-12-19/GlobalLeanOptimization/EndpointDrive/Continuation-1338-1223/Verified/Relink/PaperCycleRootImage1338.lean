import PaperCycleDetRoots1338
import PaperCycleLeftImage1338
namespace RectangularH3.EvenDivisor
open Matrix Polynomial Equiv
open scoped BigOperators Classical
noncomputable section

theorem cycle_eval_matrix1338 {I : Type*} [DecidableEq I] (p : Perm I)
    (c : I→ℂ) (d : I→ℕ) (t : ℂ) :
    (cycleColumnMatrix1338 p (fun j=> C (c j)*X^(d j))).map (evalRingHom t)=
      cycleColumnMatrix1338 p (fun j=> c j*t^(d j)) := by
  ext i j
  simp only [cycleColumnMatrix1338,Matrix.map_apply,map_add]
  split_ifs <;> simp

/-- Original cyclic matrix evaluated at any nonzero determinant root.
Exactly one actual cycle can be singular (distinct radii), hence its
actual left kernel gives the full image condition. -/
theorem paperCyclic_root_image1338 {l : ℕ} (p : Perm (Fin l)) (d : Fin l→ℕ)
    (hd : ∀ i,0<d i) (t : ℂ) (ht:t≠0)
    (hdet : ((paperCyclicMatrix1338 p d).map (evalRingHom t)).det=0) :
    ∃ ζ : Fin l→ℂ, ζ≠0 ∧
      ∀ y : Fin l→ℂ,(∃ x,((paperCyclicMatrix1338 p d).map (evalRingHom t)).mulVec x=y) ↔
        dotProduct ζ y=0 := by
  classical
  have hP : (paperCyclicMatrix1338 p d).det.eval t=0 := by
    change (evalRingHom t) ((paperCyclicMatrix1338 p d).det)=0
    rw [RingHom.map_det]
    exact hdet
  rw [paperCyclic_det1338,eval_mul,eval_C,eval_prod] at hP
  have hα : (∏ j∈Finset.univ.image (cycleRep1338 p),cycleScale1338 p d j)≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _=>cycleScale_ne_zero1338 p d j)
  have hzprod := (mul_eq_zero.mp hP).resolve_left hα
  have hx : ∃ j∈Finset.univ.image (cycleRep1338 p), (cycleRootPoly1338 (cycleHeight1338 p d) j).eval t=0 := by
    by_contra! h
    exact (Finset.prod_ne_zero_iff.mpr h) hzprod
  obtain ⟨j,hj,hjt⟩:=hx
  have hrj := cycleRoot_norm1338 (cycleHeight1338 p d) j (cycleHeight_positive1338 p d hd hj) t hjt
  obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hj
  have hrep : cycleRep1338 p j=j := by rw [←hi,cycleRep_idem1338]
  let u : Fin l→ℂ := fun k=>cycleWeight1338 p d k*t^(d k)
  have hu : ∀ k,u k≠0 := fun k=>mul_ne_zero (cycleWeight_ne_zero1338 p d k) (pow_ne_zero _ ht)
  have hgood (k : Fin l) (hk:k∈Finset.univ.image (cycleRep1338 p)) (hne:k≠j) :
    (cycleColumnMatrix1338 (cycleBlockPerm1338 p k)
        (fun i : {i // cycleRep1338 p i=k}=>u i.val)).det≠0 := by
    have hneval : (cycleRootPoly1338 (cycleHeight1338 p d) k).eval t≠0 := by
      intro h
      have hrk := cycleRoot_norm1338 (cycleHeight1338 p d) k
        (cycleHeight_positive1338 p d hd hk) t h
      have he : ((k.val+1 : ℕ):ℝ)=((j.val+1 : ℕ):ℝ) := hrk.symm.trans hrj
      exact hne (Fin.ext (Nat.add_right_cancel (Nat.cast_injective he)))
    let B := cycleColumnMatrix1338 (cycleBlockPerm1338 p k)
      (fun i : {i // cycleRep1338 p i=k}=>C (cycleWeight1338 p d i.val)*X^(d i.val))
    have hB : B.det=C (cycleScale1338 p d k)*cycleRootPoly1338 (cycleHeight1338 p d) k := by
      obtain ⟨x,_,hx⟩:=Finset.mem_image.mp hk
      let : Nonempty {i // cycleRep1338 p i=k} := ⟨⟨x,hx⟩⟩
      unfold B
      rw [cycle_det_one_orbit1338 _ _ (cycleBlock_transitive1338 p k)]
      exact paperCyclic_component_factor1338 p d k hk
    have hBe : B.map (evalRingHom t)=cycleColumnMatrix1338 (cycleBlockPerm1338 p k)
        (fun i : {i // cycleRep1338 p i=k}=>u i.val) :=
      cycle_eval_matrix1338 _ _ _ _
    rw [←hBe]
    change ((evalRingHom t).mapMatrix B).det≠0
    rw [←RingHom.map_det]
    change B.det.eval t≠0
    rw [hB,eval_mul,eval_C]
    exact mul_ne_zero (cycleScale_ne_zero1338 p d k) hneval
  have hA : (paperCyclicMatrix1338 p d).map (evalRingHom t)=cycleColumnMatrix1338 p u :=
    cycle_eval_matrix1338 p _ _ t
  have hdetect : ∀ z : Fin l→ℂ, ((paperCyclicMatrix1338 p d).map (evalRingHom t)).transpose.mulVec z=0→z j=0→z=0 := by
    rw [hA]
    intro z
    exact cycle_left_detect1338 p u z hu j hrep hgood
  obtain ⟨ζ,hζ,_,hiff⟩:=left_image_of_coordinate_detector1338 _ hdet j hdetect
  exact ⟨ζ,hζ,hiff⟩

/-- The precise common actual evaluation roots and left image conditions
for consumption by V24 §6.12–13, with no missing polynomial determinant
or independent point-wise specialization. -/
theorem paperCyclic_full_root_image1338 {l : ℕ} (p : Perm (Fin l)) (d : Fin l→ℕ)
    (hd : ∀ j,0<d j) :
    ∃ (t : Fin (∑ j,d j)→ℂ) (a : ℂ) (ζ : Fin (∑ j,d j)→Fin l→ℂ),
      Function.Injective t ∧ (∀ j,t j≠0) ∧ a≠0 ∧
      (paperCyclicMatrix1338 p d).det=C a*∏ j,(X-C (t j)) ∧
      (∀ i,ζ i≠0 ∧ ∀ y : Fin l→ℂ,
        (∃ x,((paperCyclicMatrix1338 p d).map (evalRingHom (t i))).mulVec x=y) ↔ dotProduct (ζ i) y=0) := by
  classical
  obtain ⟨t,a,hti,ht,ha,hpoly⟩:=paperCyclic_root_roster1338 p d hd
  have hdet (i : Fin (∑ j,d j)) : ((paperCyclicMatrix1338 p d).map (evalRingHom (t i))).det=0 := by
    change ((evalRingHom (t i)).mapMatrix (paperCyclicMatrix1338 p d)).det=0
    rw [←RingHom.map_det,hpoly]
    change (C a * (∏ j, (X - C (t j)))).eval (t i)=0
    rw [eval_mul,eval_C,eval_prod]
    have he : (∏ j, (X - C (t j)).eval (t i)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    rw [he,mul_zero]
  choose ζ hζ using fun i=>paperCyclic_root_image1338 p d hd (t i) (ht i) (hdet i)
  exact ⟨t,a,ζ,hti,ht,ha,hpoly,hζ⟩

#print axioms paperCyclic_root_image1338
#print axioms paperCyclic_full_root_image1338
end
end RectangularH3.EvenDivisor
