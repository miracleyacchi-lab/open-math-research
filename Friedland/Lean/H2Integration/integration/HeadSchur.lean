import Head13Reduction

/-! A row-pivot Schur certificate for all head/core instances.
The pivot maps need not be trusted or proved injective ahead of time.
The only nonsingularity targets are the border minors and one core minor.
The correction rows are derived, never checked as an independent dense file. -/
namespace ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort
open Matrix HeadCoreFiniteKernel
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {b c l r q s : ℕ}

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

def HeadSchur (a q h k r : ℕ) (D : Data) :=
  let A := fun i : Fin q => modM (localMatrix (a:=a) (h:=h) (k:=k) D i)
  SchurData (modM (coreMatrix (a:=a) (q:=q) (h:=h) (k:=k) D))
    (fun i => border (b:=nb a h) (c:=nc a h) (A i))
    (fun i => center (b:=nb a h) (c:=nc a h) (A i)) r

theorem width13_schur (h : HeadSchur 13 8 7 17 55 HeadCoreAnchor13_23.data) :
    SquareWidthAnchors.BoundedSquare 13 23 :=
  reduce13 (schur_products _ _ _ h)

#print axioms schur_products
#print axioms width13_schur
end
end ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort
