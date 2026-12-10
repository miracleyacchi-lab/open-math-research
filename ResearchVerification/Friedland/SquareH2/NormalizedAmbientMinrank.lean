import ResearchVerification.Friedland.AmbientMinrank

/-! Use the radial equations of the m actual own coordinate marks
in the ambient scalar minrank gate. First choose the full long-pair
tuple on the common open where its two own m-by-m factor matrices
are invertible. Freeze these matrices and pull the ambient polynomial
back to the external coordinates by the actual invertible maps.
The pullback is nonzero at the inverse-transformed original tuple.

This proves a normalized OPEN condition, not an incompatible second
existential choice of the external factors. The count is m+E, not E. -/

namespace ResearchVerification.Friedland.SquareH2.NormalizedAmbientMinrank

open MvPolynomial Matrix
open scoped BigOperators

variable {m E : ℕ}

abbrev Full (m E : ℕ) := (Fin m ⊕ Fin E) × (Fin m ⊕ Fin m)
abbrev External (m E : ℕ) := Fin E × (Fin m ⊕ Fin m)
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

def side (left : Bool) (i : Fin m) : Fin m ⊕ Fin m :=
  if left then .inl i else .inr i

noncomputable def ownPoly (left : Bool) : Matrix (Fin m) (Fin m)
    (MvPolynomial (Full m E) ℂ) :=
  fun i k => X (.inl k,side left i)

def unitTuple : Full m E → ℂ
  | (.inl k,.inl i) => if i=k then 1 else 0
  | (.inl k,.inr i) => if i=k then 1 else 0
  | (.inr _,_) => 0

theorem own_det_eval (left : Bool) (v : Full m E → ℂ) :
    eval v (ownPoly (m:=m) (E:=E) left).det =
      ((ownPoly left).map (eval v)).det := by
  rw [RingHom.map_det,RingHom.mapMatrix_apply]

theorem own_det_nonzero (left : Bool) :
    (ownPoly (m:=m) (E:=E) left).det ≠ 0 := by
  classical
  have h : (ownPoly (m:=m) (E:=E) left).map (eval unitTuple)=
      (1 : Mat m) := by
    ext i k
    cases left <;> simp [ownPoly,side,unitTuple,Matrix.map_apply,Matrix.one_apply]
  intro hz
  have hv := own_det_eval left (unitTuple (m:=m) (E:=E))
  rw [hz,map_zero,h,Matrix.det_one] at hv
  exact zero_ne_one hv

noncomputable def embedPoly (Y Z : Mat m) :
    Full m E → MvPolynomial (External m E) ℂ
  | (.inl k,.inl i) => C (Y i k)
  | (.inl k,.inr j) => C (Z j k)
  | (.inr r,.inl i) => ∑ k,C (Y i k)*X (r,.inl k)
  | (.inr r,.inr j) => ∑ k,C (Z j k)*X (r,.inr k)

def join (Y Z : Mat m) (v : External m E → ℂ) : Full m E → ℂ
  | (.inl k,.inl i) => Y i k
  | (.inl k,.inr j) => Z j k
  | (.inr r,.inl i) => Y.mulVec (fun k => v (r,.inl k)) i
  | (.inr r,.inr j) => Z.mulVec (fun k => v (r,.inr k)) j

theorem eval_embed (Y Z : Mat m) (v : External m E → ℂ) :
    (fun q => eval v (embedPoly Y Z q))=join Y Z v := by
  funext q
  rcases q with ⟨k|r,i|j⟩ <;>
    simp [embedPoly,join,Matrix.mulVec,dotProduct]

noncomputable def pull (Y Z : Mat m) (Q : MvPolynomial (Full m E) ℂ) :
    MvPolynomial (External m E) ℂ :=
  MvPolynomial.aeval (embedPoly Y Z) Q

theorem pull_eval (Y Z : Mat m) (Q : MvPolynomial (Full m E) ℂ)
    (v : External m E → ℂ) :
    eval v (pull Y Z Q)=eval (join Y Z v) Q := by
  have H : (MvPolynomial.aeval v).comp (MvPolynomial.aeval (embedPoly Y Z)) =
      MvPolynomial.aeval (join Y Z v) := by
    ext q
    simp only [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_eq_eval]
    exact congrFun (eval_embed Y Z v) q
  simpa only [pull,AlgHom.comp_apply,MvPolynomial.aeval_eq_eval] using
    DFunLike.congr_fun H Q

def bilinear (A : Mat m) (y z : Fin m → ℂ) : ℂ :=
  dotProduct y (A.mulVec z)

theorem bilinear_eq_sum (A : Mat m) (y z : Fin m → ℂ) :
    bilinear A y z=∑ i,∑ j,A i j*y i*z j := by
  unfold bilinear
  rw [Matrix.dot_mulVec_eq_sum_sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bilinear_transport (A Y Z M : Mat m) (h : Y.transpose*A*Z=M)
    (y z : Fin m → ℂ) :
    bilinear A (Y.mulVec y) (Z.mulVec z)=bilinear M y z := by
  unfold bilinear
  calc
    _ = dotProduct (A.mulVec (Z.mulVec z)) (Y.mulVec y) := dotProduct_comm _ _
    _ = dotProduct y (Y.transpose.mulVec (A.mulVec (Z.mulVec z))) :=
      (Matrix.dotProduct_transpose_mulVec Y y (A.mulVec (Z.mulVec z))).symm
    _ = _ := by rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h]

noncomputable def basis (i : Fin m) : Fin m → ℂ := Pi.single i 1

theorem basis_image (Y : Mat m) (k : Fin m) :
    Y.mulVec (basis k)=fun i => Y i k := by
  funext i
  simp [basis,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]

theorem bilinear_basis (M : Mat m) (k : Fin m) :
    bilinear M (basis k) (basis k)=M k k := by
  rw [bilinear_eq_sum]
  simp [basis,Pi.single_apply,mul_ite]

/-- Every scalar matrix satisfying the fixed own diagonal equations
and the E external radial equations is zero if its rank is <=H,
on a nonempty polynomial open of the normalized external factors. -/
theorem normalized_open (H : ℕ) (hH : 0 < H) (hm : H ≤ m)
    (hbudget : H*(2*m-H) ≤ m+E) :
    ∃ Q : MvPolynomial (External m E) ℂ,Q ≠ 0 ∧
      ∀ v : External m E → ℂ,eval v Q ≠ 0 →
        ∀ M : Mat m,M.rank ≤ H → (∀ i,M i i=0) →
          (∀ r,(∑ i,∑ j,M i j*v (r,.inl i)*v (r,.inr j))=0) → M=0 := by
  classical
  obtain ⟨P,hP,hgood⟩ := AmbientMinrank.radial_minrank_open
    (J:=Fin m) (C:=Fin m) (R:=Fin m ⊕ Fin E) H hH
    (by simpa only [Fintype.card_fin] using hm)
    (by simpa only [Fintype.card_fin] using hm)
    (by simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using hbudget)
  let PY := (ownPoly (m:=m) (E:=E) true).det
  let PZ := (ownPoly (m:=m) (E:=E) false).det
  have hprod : P*PY*PZ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hP (own_det_nonzero true)) (own_det_nonzero false)
  have hex : ∃ w : Full m E → ℂ,eval w (P*PY*PZ)≠0 := by
    by_contra! h
    apply hprod
    apply MvPolynomial.funext
    intro w
    rw [h w,map_zero]
  obtain ⟨w,hw⟩ := hex
  rw [map_mul,map_mul] at hw
  have hwP := left_ne_zero_of_mul (left_ne_zero_of_mul hw)
  let Y : Mat m := (ownPoly true).map (eval w)
  let Z : Mat m := (ownPoly false).map (eval w)
  have hY : IsUnit Y.det := isUnit_iff_ne_zero.mpr (by
    change ((ownPoly true).map (eval w)).det ≠ 0
    rw [← own_det_eval]
    exact right_ne_zero_of_mul (left_ne_zero_of_mul hw))
  have hZ : IsUnit Z.det := isUnit_iff_ne_zero.mpr (by
    change ((ownPoly false).map (eval w)).det ≠ 0
    rw [← own_det_eval]
    exact right_ne_zero_of_mul hw)
  let v₀ : External m E → ℂ := fun q => q.2.elim
    (fun i => Y⁻¹.mulVec (fun k => w (.inr q.1,.inl k)) i)
    (fun j => Z⁻¹.mulVec (fun k => w (.inr q.1,.inr k)) j)
  have hjoin : join Y Z v₀=w := by
    funext q
    rcases q with ⟨k|r,i|j⟩
    · simp [join,Y,ownPoly,side,Matrix.map_apply]
    · simp [join,Z,ownPoly,side,Matrix.map_apply]
    · change Y.mulVec (Y⁻¹.mulVec (fun k => w (.inr r,.inl k))) i=_
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv Y hY,Matrix.one_mulVec]
    · change Z.mulVec (Z⁻¹.mulVec (fun k => w (.inr r,.inr k))) j=_
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv Z hZ,Matrix.one_mulVec]
  have hQ : pull Y Z P ≠ 0 := by
    intro hz
    have he := pull_eval Y Z P v₀
    rw [hz,map_zero,hjoin] at he
    exact hwP he.symm
  refine ⟨pull Y Z P,hQ,?_⟩
  intro v hv M hr hd hrad
  rw [pull_eval] at hv
  let A : Mat m := Y.transpose⁻¹*M*Z⁻¹
  have hA : A.rank ≤ H :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hr)
  have hYt : IsUnit Y.transpose.det := by simpa only [Matrix.det_transpose] using hY
  have hAZ : A*Z=Y.transpose⁻¹*M := by
    change (Y.transpose⁻¹*M)*Z⁻¹*Z=_
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul Z hZ,Matrix.mul_one]
  have hT : Y.transpose*A*Z=M := by
    rw [Matrix.mul_assoc,hAZ,Matrix.mul_nonsing_inv_cancel_left _ _ hYt]
  have hradA (r : Fin m ⊕ Fin E) :
      (∑ i,∑ j,A i j*join Y Z v (r,.inl i)*join Y Z v (r,.inr j))=0 := by
    rw [← bilinear_eq_sum]
    cases r with
    | inl k =>
      change bilinear A (fun i => Y i k) (fun j => Z j k)=0
      rw [← basis_image Y k,← basis_image Z k,bilinear_transport A Y Z M hT,bilinear_basis]
      exact hd k
    | inr k =>
      change bilinear A (Y.mulVec (fun i => v (k,.inl i)))
        (Z.mulVec (fun j => v (k,.inr j)))=0
      rw [bilinear_transport A Y Z M hT,bilinear_eq_sum]
      exact hrad k
  have hzero := hgood (join Y Z v) hv A hA hradA
  rw [hzero,Matrix.mul_zero,Matrix.zero_mul] at hT
  exact hT.symm

#print axioms bilinear_transport
#print axioms normalized_open

end ResearchVerification.Friedland.SquareH2.NormalizedAmbientMinrank
