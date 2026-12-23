import PaperCycleFactors1338
namespace RectangularH3.EvenDivisor
open Matrix Equiv
open scoped BigOperators Classical
noncomputable section

theorem cycle_left_action1338 {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R]
    (p : Perm I) (u z : I→R) (j : I) :
    (cycleColumnMatrix1338 p u).transpose.mulVec z j=z j+u j*z (p j) := by
  classical
  change (∑ i,((if i=j then 1 else 0)+(if i=p j then u j else 0))*z i)=_
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul]
  simp

/-- In one orbit, a zero coordinate of a true left kernel propagates.
There is no fictitious independent copy of its previous/next labels. -/
theorem cycle_left_zero_on_orbit1338 {I : Type*} [Fintype I] [DecidableEq I]
    (p : Perm I) (u z : I→ℂ) (hu : ∀ i,u i≠0)
    (hz : (cycleColumnMatrix1338 p u).transpose.mulVec z=0)
    (i j : I) (hij : p.SameCycle i j) (h0:z i=0) : z j=0 := by
  obtain ⟨n,rfl⟩:=hij.exists_nat_pow_eq
  clear hij
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    have hh := congrFun hz ((p^n) i)
    rw [cycle_left_action1338 p u z,ih,zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hu _)

/-- At a root on one chosen orbit, all other nonsingular orbit components
are forced to zero; one marked coordinate then detects the entire left
kernel. This is the actual §6.12 codimension-one input. -/
theorem cycle_left_detect1338 {I : Type*} [Fintype I] [LinearOrder I]
    (p : Perm I) (u z : I→ℂ) (hu : ∀ i,u i≠0) (j : I)
    (hrep : cycleRep1338 p j=j)
    (hgood : ∀ k, k∈Finset.univ.image (cycleRep1338 p) → k≠j →
      (cycleColumnMatrix1338 (cycleBlockPerm1338 p k)
        (fun i : {i // cycleRep1338 p i=k}=>u i.val)).det≠0)
    (hz : (cycleColumnMatrix1338 p u).transpose.mulVec z=0)
    (hj : z j=0) : z=0 := by
  funext i
  by_cases hi : cycleRep1338 p i=j
  · apply cycle_left_zero_on_orbit1338 p u z hu hz j i _ hj
    exact (cycleRep_eq_iff1338 p j i).mp (hrep.trans hi.symm)
  · let k:=cycleRep1338 p i
    let B := {x // cycleRep1338 p x=k}
    let zB : B→ℂ := fun a=>z a.val
    let uB : B→ℂ := fun a=>u a.val
    let A := cycleColumnMatrix1338 (cycleBlockPerm1338 p k) uB
    have hdet : A.transpose.det≠0 := by
      rw [Matrix.det_transpose]
      exact hgood k (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩) hi
    have hker : A.transpose.mulVec zB=0 := by
      funext x
      rw [show A=cycleColumnMatrix1338 (cycleBlockPerm1338 p k) uB by rfl,
        cycle_left_action1338]
      have hh := congrFun hz x.val
      rw [cycle_left_action1338] at hh
      exact hh
    have hin : Function.Injective A.transpose.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    have hb : zB=0 := hin (by simpa using hker)
    exact congrFun hb ⟨i,rfl⟩

#print axioms cycle_left_detect1338
end
end RectangularH3.EvenDivisor
