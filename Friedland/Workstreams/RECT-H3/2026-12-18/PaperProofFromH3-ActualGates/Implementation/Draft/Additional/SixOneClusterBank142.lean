import SixOneClusterAssembly141
import SixOneClusterSlope141

/-! A literal polynomial ordinary/derivative bank for all normalized
receivers, with its exact diagonal factorization into the pre-collision
normalized source rows. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Polynomial Matrix
noncomputable section

variable {F T G : Type*} [Field F] [DecidableEq G]
variable {Rows Ord Der : G → Type*}

structure ClusterArm (F T : Type*) {G : Type*} (Rows : G → Type*) where
  n : ℕ
  atLabel : T
  omitted : Fin (n+1) → T
  weight : Fin (n+1) → F
  receiverFactor : ∀ g,Fin (n+1) → Rows g → F

variable (cluster : T → G) (center : G → F) (u v : T → F)

def armGuard (a : ClusterArm F T Rows) : Polynomial F :=
  clusterPolyGuard cluster center u a.atLabel a.omitted

def armPoly (a : ClusterArm F T Rows) (g : G) (r : Rows g) : Polynomial F :=
  clusterPolyRow cluster center u v g a.atLabel a.omitted a.weight
    (fun j (_ : Fin 1) => a.receiverFactor g j r) 0

def armActual (η : F) (a : ClusterArm F T Rows) (g : G) (r : Rows g) : F :=
  ∑ j,a.weight j*((η*clusterVel cluster v g (a.omitted j)-η*clusterVel cluster v g a.atLabel)/
      (clusterSlope cluster center u η (a.omitted j)-clusterSlope cluster center u η a.atLabel))*
        a.receiverFactor g j r

theorem armPoly_actual (η : F) (hη : η≠0) (a : ClusterArm F T Rows)
    (ha : (armGuard cluster center u a).eval η≠0) (g : G) (r : Rows g) :
    (armPoly cluster center u v a g r).eval η =
      (armGuard cluster center u a).eval η * armActual cluster center u v η a g r :=
  clusterPolyRow_literal cluster center u v g a.atLabel a.omitted a.weight
    (fun j (_ : Fin 1) => a.receiverFactor g j r) 0 η hη ha

def bankOrdinary (o : ∀ g,Ord g → Rows g → F) (i : Σ g,Rows g) (h : G) (j : Ord h) : F :=
  if e : i.1=h then o h j (e ▸ i.2) else 0

def clusterBankPoly (o : ∀ g,Ord g → Rows g → F) (a : ∀ g,Der g → ClusterArm F T Rows) :
    Matrix (Σ g,Rows g) (Σ g,Ord g ⊕ Der g) (Polynomial F) :=
  Matrix.of fun i j =>
    j.2.elim (fun k => C (bankOrdinary o i j.1 k))
      (fun l => armPoly cluster center u v (a j.1 l) i.1 i.2)

def clusterBankActual (o : ∀ g,Ord g → Rows g → F) (a : ∀ g,Der g → ClusterArm F T Rows)
    (η : F) : Matrix (Σ g,Rows g) (Σ g,Ord g ⊕ Der g) F :=
  Matrix.of fun i j =>
    j.2.elim (fun k => bankOrdinary o i j.1 k)
      (fun l => armActual cluster center u v η (a j.1 l) i.1 i.2)

variable [Fintype G] [∀ g,Fintype (Rows g)] [∀ g,Fintype (Ord g)] [∀ g,Fintype (Der g)]

def bankGuard (a : ∀ g,Der g → ClusterArm F T Rows) : Polynomial F :=
  ∏ j : Σ g,Der g,armGuard cluster center u (a j.1 j.2)

omit [∀ g,Fintype (Rows g)] in
theorem bankGuard_zero (a : ∀ g,Der g → ClusterArm F T Rows)
    (hc : Function.Injective center) (hu : Function.Injective u)
    (ho : ∀ g (j : Der g) k,(a g j).omitted k≠(a g j).atLabel) :
    (bankGuard cluster center u a).eval 0≠0 := by
  unfold bankGuard
  rw [eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun j _ =>
    clusterGuard_at_zero cluster center u hc hu _ _ (ho j.1 j.2)

omit [∀ g,Fintype (Rows g)] in
theorem bank_diagonal_factor (o : ∀ g,Ord g → Rows g → F)
    (a : ∀ g,Der g → ClusterArm F T Rows) (η : F)
    (hη : η≠0) (hG : (bankGuard cluster center u a).eval η≠0) :
    ∃ B : Matrix (Σ g,Ord g ⊕ Der g) (Σ g,Ord g ⊕ Der g) F,
      clusterBankActual cluster center u v o a η * B =
        (clusterBankPoly cluster center u v o a).map (evalRingHom η) := by
  classical
  let w (j : Σ g,Ord g ⊕ Der g) :=
    j.2.elim (fun _ => (1:F)) (fun l => (armGuard cluster center u (a j.1 l)).eval η)
  refine ⟨Matrix.diagonal w,?_⟩
  ext i j
  rw [Matrix.mul_diagonal]
  obtain ⟨h,j⟩ := j
  cases j with
  | inl k =>
    change bankOrdinary o i h k*1 = (C (bankOrdinary o i h k)).eval η
    rw [mul_one,eval_C]
  | inr l =>
    change armActual cluster center u v η (a h l) i.1 i.2 *
      (armGuard cluster center u (a h l)).eval η =
        (armPoly cluster center u v (a h l) i.1 i.2).eval η
    have hh : (armGuard cluster center u (a h l)).eval η≠0 := by
      unfold bankGuard at hG
      rw [eval_prod] at hG
      exact Finset.prod_ne_zero_iff.mp hG ⟨h,l⟩ (Finset.mem_univ _)
    rw [armPoly_actual cluster center u v η hη _ hh,mul_comm]

omit [∀ g,Fintype (Rows g)] [∀ g,Fintype (Ord g)] in
theorem bankPoly_off_at_zero (o : ∀ g,Ord g → Rows g → F)
    (a : ∀ g,Der g → ClusterArm F T Rows)
    (hA : ∀ g j,cluster (a g j).atLabel=g)
    (hG : (bankGuard cluster center u a).eval 0≠0) :
    ∀ g h,g≠h → ∀ (i : Rows g) (j : Ord h ⊕ Der h),
      (clusterBankPoly cluster center u v o a ⟨g,i⟩ ⟨h,j⟩).eval 0=0 := by
  intro g h hne i j
  cases j with
  | inl k =>
    change (C (bankOrdinary o ⟨g,i⟩ h k)).eval 0=0
    simp [bankOrdinary,hne]
  | inr l =>
    have hh : (armGuard cluster center u (a h l)).eval 0≠0 := by
      unfold bankGuard at hG
      rw [eval_prod] at hG
      exact Finset.prod_ne_zero_iff.mp hG ⟨h,l⟩ (Finset.mem_univ _)
    change (armPoly cluster center u v (a h l) g i).eval 0=0
    exact clusterPolyRow_limit_other cluster center u v g _ _ _ _ 0
      (by rw [hA h l]; exact hne.symm) hh

variable [Infinite F]

/-- If every receiver is completed at the common zero-collision bank,
its ordinary and derivative rows in the actual nonzero normalized bank
have full rank at one common slope parameter. -/
theorem cluster_bank_surj (o : ∀ g,Ord g → Rows g → F)
    (a : ∀ g,Der g → ClusterArm F T Rows)
    (hA : ∀ g j,cluster (a g j).atLabel=g)
    (hG : (bankGuard cluster center u a).eval 0≠0)
    (hlocal : ∀ g,Function.Surjective
      (blockRestrict ((clusterBankPoly cluster center u v o a).map (evalRingHom 0)) g).mulVec) :
    ∃ η : F,η≠0 ∧ Function.Surjective (clusterBankActual cluster center u v o a η).mulVec :=
  cluster_lift_actual (clusterBankPoly cluster center u v o a)
    (clusterBankActual cluster center u v o a)
    (bankPoly_off_at_zero cluster center u v o a hA hG) hlocal
    (bankGuard cluster center u a) hG (bank_diagonal_factor cluster center u v o a)

#print axioms bank_diagonal_factor
#print axioms bankPoly_off_at_zero
#print axioms cluster_bank_surj
end
end RectangularH3.FirstAxes.SixOne
