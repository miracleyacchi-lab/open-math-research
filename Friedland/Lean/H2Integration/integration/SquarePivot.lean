import SquareNew
namespace ResearchVerification.Friedland.SquareH2.PivotWitness
open Matrix HeadCoreFiniteKernel
noncomputable section
set_option maxHeartbeats 2400000
variable {q b c l s r : ℕ}
local notation "F" => ZMod 1009
local instance pivotPrime : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩

def border (A : Matrix (Fin l) (Fin (b+c)) F) : Matrix (Fin l) (Fin b) F :=
  A.submatrix id (fun j => finSumFinEquiv (Sum.inl j : Fin b ⊕ Fin c))
def center (A : Matrix (Fin l) (Fin (b+c)) F) : Matrix (Fin l) (Fin c) F :=
  A.submatrix id (fun j => finSumFinEquiv (Sum.inr j : Fin b ⊕ Fin c))

theorem split_mul (A : Matrix (Fin l) (Fin (b+c)) F) (v : Fin c → F) (z : Fin b → F) :
    A *ᵥ localVec v z = border A *ᵥ z + center A *ᵥ v := by
  funext i
  simp only [mulVec,dotProduct,Pi.add_apply]
  rw [← (finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)).sum_comp,Fintype.sum_sum_type]
  simp [border,center,localVec]

def reduced (C : Matrix (Fin s) (Fin c) F) (R : Fin q → Matrix (Fin r) (Fin c) F) :
    Matrix (Fin s ⊕ Fin q × Fin r) (Fin c) F :=
  fun i => Sum.elim C (fun p => R p.1 p.2) i

/-- Each local matrix is tested by a left inverse on its border and a
set of combinations killing the border. No comparison with a particular
Gaussian elimination trace is needed. -/
theorem local_by_products
    (C : Matrix (Fin s) (Fin c) ℤ)
    (A : Fin q → Matrix (Fin l) (Fin (b+c)) ℤ)
    (U : Fin q → Matrix (Fin b) (Fin l) F)
    (V : Fin q → Matrix (Fin r) (Fin l) F)
    (R : Fin q → Matrix (Fin r) (Fin c) F)
    (Z : Matrix (Fin c) (Fin s ⊕ Fin q × Fin r) F)
    (hu : ∀ i,U i * border (b:=b) (c:=c) (modM (A i)) = 1)
    (hv : ∀ i,V i * border (b:=b) (c:=c) (modM (A i)) = 0)
    (hr : ∀ i,V i * center (b:=b) (c:=c) (modM (A i)) = R i)
    (hz : Z * reduced (modM C) R = 1)
    (v : Fin c → F) (z : Fin q → Fin b → F)
    (hc : (modM C).mulVec v=0)
    (ha : ∀ i,(modM (A i)).mulVec (localVec v (z i))=0) :
    v=0 ∧ ∀ i,z i=0 := by
  have hA (i : Fin q) := ha i
  simp only [split_mul] at hA
  have hR (i : Fin q) : R i *ᵥ v=0 := by
    have h := congrArg (V i).mulVec (hA i)
    rw [mulVec_add,mulVec_mulVec,mulVec_mulVec,hv,hr,zero_mulVec,zero_add,mulVec_zero] at h
    exact h
  have he : reduced (modM C) R *ᵥ v=0 := by
    funext i
    rcases i with i|⟨i,j⟩
    · exact congrFun hc i
    · exact congrFun (hR i) j
  have hzero := congrArg Z.mulVec he
  rw [mulVec_mulVec,hz,one_mulVec,mulVec_zero] at hzero
  refine ⟨hzero,fun i => ?_⟩
  have h := congrArg (U i).mulVec (hA i)
  rw [hzero,mulVec_zero,add_zero,mulVec_mulVec,hu,one_mulVec,mulVec_zero] at h
  exact h
def selectRows {I K : Type} [DecidableEq K] (p : I → K) : Matrix I K F :=
  fun i k => if k=p i then 1 else 0

theorem select_mul {I K L : Type} [Fintype K] [DecidableEq K] (p : I → K)
    (A : Matrix K L F) : selectRows p * A = A.submatrix p id := by
  ext
  simp [selectRows,Matrix.mul_apply]

def pivotInv (B : Matrix (Fin l) (Fin b) F) (p : Fin b → Fin l) :=
  (B.submatrix p id)⁻¹ * selectRows p

theorem pivot_ok (B : Matrix (Fin l) (Fin b) F) (p : Fin b → Fin l)
    (h : IsUnit (B.submatrix p id)) : pivotInv B p * B = 1 := by
  rw [pivotInv,Matrix.mul_assoc,select_mul,Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp h)]

def residualRows (B : Matrix (Fin l) (Fin b) F) (p : Fin b → Fin l) (j : Fin r → Fin l) :=
  selectRows j - B.submatrix j id * pivotInv B p

def schurRows (B : Matrix (Fin l) (Fin b) F) (W : Matrix (Fin l) (Fin c) F)
    (p : Fin b → Fin l) (j : Fin r → Fin l) :=
  W.submatrix j id - B.submatrix j id * ((B.submatrix p id)⁻¹ * W.submatrix p id)

theorem schur_ok (B : Matrix (Fin l) (Fin b) F) (W : Matrix (Fin l) (Fin c) F)
    (p : Fin b → Fin l) (j : Fin r → Fin l) (h : IsUnit (B.submatrix p id)) :
    residualRows B p j * B = 0 ∧ residualRows B p j * W = schurRows B W p j := by
  constructor
  · rw [residualRows,Matrix.sub_mul,select_mul,Matrix.mul_assoc,pivot_ok B p h,Matrix.mul_one,sub_self]
  · rw [residualRows,Matrix.sub_mul,select_mul,Matrix.mul_assoc,pivotInv,Matrix.mul_assoc,select_mul]
    rfl

def SchurData (C : Matrix (Fin s) (Fin c) F)
    (B : Fin q → Matrix (Fin l) (Fin b) F) (W : Fin q → Matrix (Fin l) (Fin c) F)
    (r : ℕ) : Prop :=
  ∃ (p : Fin q → Fin b → Fin l) (j : Fin q → Fin r → Fin l)
      (e : Fin c → Fin s ⊕ Fin q × Fin r),
    (∀ i,IsUnit ((B i).submatrix (p i) id)) ∧
    IsUnit ((reduced C (fun i => schurRows (B i) (W i) (p i) (j i))).submatrix e id)

theorem schur_products (C : Matrix (Fin s) (Fin c) F)
    (B : Fin q → Matrix (Fin l) (Fin b) F) (W : Fin q → Matrix (Fin l) (Fin c) F)
    (h : SchurData C B W r) :
    ∃ (U : Fin q → Matrix (Fin b) (Fin l) F) (V : Fin q → Matrix (Fin r) (Fin l) F)
      (R : Fin q → Matrix (Fin r) (Fin c) F) (Z : Matrix (Fin c) (Fin s ⊕ Fin q × Fin r) F),
      (∀ i,U i * B i=1) ∧ (∀ i,V i * B i=0) ∧ (∀ i,V i * W i=R i) ∧ Z * reduced C R=1 := by
  obtain ⟨p,j,e,hp,he⟩ := h
  let R := fun i => schurRows (B i) (W i) (p i) (j i)
  let S := reduced C R
  refine ⟨fun i => pivotInv (B i) (p i),fun i => residualRows (B i) (p i) (j i),
    R,(S.submatrix e id)⁻¹ * selectRows e,fun i => pivot_ok _ _ (hp i),
    fun i => (schur_ok _ (W i) _ (j i) (hp i)).1,
    fun i => (schur_ok _ _ _ _ (hp i)).2,?_⟩
  rw [Matrix.mul_assoc,select_mul]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp he)


open LiteralParameterGlue
set_option maxRecDepth 7200
/-- The polynomial gluing theorem supplies every off-diagonal pair at once.
No cross determinant computations are needed for any of the head counts. -/
def AtHead {a q h k : ℕ} (D : Data ℤ a q h k) (r : ℕ) :=
  let A := fun i => modM (localMatrix D i)
  SchurData (modM (coreMatrix D))
    (fun i => border (b:=nb a h) (c:=nc a h) (A i))
    (fun i => center (b:=nb a h) (c:=nc a h) (A i)) r

theorem bounded (a m q h k : ℕ) {r : ℕ} (ha : 2≤a)
    (hm : m=q*2+h) (hr : SquareWidthAnchors.expected a m=q*a+k)
    (D : Data ℤ a q h k) (hD : AtHead D r) : SquareWidthAnchors.BoundedSquare a m := by
  obtain ⟨U,V,R,Z,hu,hv,hR,hZ⟩ := schur_products _ _ _ hD
  apply bounded_of_modular a m q h k ha hm hr D
  rw [← mapJoint,jointMatrix,HeadCoreJointLift.joint_map]
  exact HeadCoreJointLift.kernel _ _
    (local_by_products (coreMatrix D) (localMatrix D) U V R Z hu hv hR hZ)

#print axioms bounded
#print axioms schur_products
end
end ResearchVerification.Friedland.SquareH2.PivotWitness
