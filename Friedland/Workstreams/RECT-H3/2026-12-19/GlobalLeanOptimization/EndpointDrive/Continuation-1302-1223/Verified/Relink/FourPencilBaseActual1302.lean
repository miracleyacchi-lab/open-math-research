import FourPencilGeneric1302
import FourV24PencilBase1225
namespace RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

def physicalP0_1302 (b k : ℕ) : Matrix (Fin k) (Fin 2×Fin b) ℂ :=
  fun i p=>if p.1=0 then (if p.2.val=i.val+1 then 1 else 0)
    else -(if p.2.val=i.val then 1 else 0)

theorem physicalP0_pencil1302 {b k : ℕ} (t : ℂ) :
    pairPencil1302 (physicalP0_1302 b k) t=basePencil1225 b k t := by
  ext i j
  simp [pairPencil1302,physicalP0_1302,basePencil1225,sub_eq_add_neg]

theorem physicalP0_surj1302 {b k : ℕ} (h : k<b) :
    Function.Surjective (physicalP0_1302 b k).mulVec := by
  classical
  intro u
  let e : Fin k↪Fin b := basePencilPivot1225 (by omega)
  let v (p : Fin 2×Fin b) : ℂ := if p.1=0 then seatVec1225 e u p.2 else 0
  refine ⟨v,?_⟩
  let A : Matrix (Fin k) (Fin b) ℂ := fun i j=>physicalP0_1302 b k i (0,j)
  have hA : A.submatrix id e=1 := by
    ext i j
    change (if (e j).val=i.val+1 then (1:ℂ) else 0)=_
    have he : (e j).val=j.val+1 := rfl
    rw [he,Matrix.one_apply]
    by_cases hij : i=j
    · subst j; simp
    · have hh : j.val+1≠i.val+1 := by
        intro hh
        exact hij (Fin.ext (by omega))
      rw [if_neg hh,if_neg hij]
  have h := mulVec_seat1225 A e u
  rw [hA,Matrix.one_mulVec] at h
  funext i
  change (∑ p : Fin 2×Fin b,physicalP0_1302 b k i p*v p)=u i
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  have hh := congrFun h i
  change (∑ j : Fin b,A i j*seatVec1225 e u j)=u i at hh
  simpa [v,A] using hh

theorem physicalP0_native_kernel1302 {b k : ℕ} (h : k<b) :
    ∀ i : PencilRoster1302 b k,
      pairPencil1302 (physicalP0_1302 b k) (pencilSlope1302 i)*ᵥpencilY1302 h i=0 := by
  intro i
  rw [physicalP0_pencil1302]
  rcases i with i|q
  · change basePencil1225 b k (pencilSlope1302 (.inl i))*ᵥ
      corePower1225 b k (pencilSlope1302 (.inl i))=0
    exact base_pencil_power_kernel1225 (by omega) _
  · change basePencil1225 b k (pencilSlope1302 (.inr q))*ᵥ
      (fun j=>if j=extraAxis1302 h q.1 then 1 else 0)=0
    exact base_pencil_extra_kernel1225 _ _ (by
      change k<k+1+q.1.val
      omega)

theorem physicalP0_pivots1302 {b k : ℕ} (h : k<b) :
    ∀ i : PencilRoster1302 b k,
      ((pairPencil1302 (physicalP0_1302 b k) (pencilSlope1302 i)).submatrix id
        (basePencilPivot1225 (by omega : k+1≤b))).det=1 := by
  intro i
  rw [physicalP0_pencil1302]
  exact base_pencil_pivot_det1225 (by omega) _

/-- V24 Lemma 6.11, k<b, actual rank-one basis on a common principal
open of the full matrix P. No separate specialization of P for its slopes. -/
theorem generic_pencil_real_pair_frame_roster1302 {b k : ℕ} (h : k<b) :
    Contact.Generic (fun z : PCoords1302 b k→ℂ =>
      ∃ y : PencilRoster1302 b k→Fin b→ℂ,
        Function.Injective (pencilSlope1302 (b:=b) (k:=k)) ∧
        Function.Surjective (rawP1302 z).mulVec ∧
        Function.Injective (pairMatrix1302 pencilSlope1302 y).mulVec ∧
        LinearMap.range (pairMatrix1302 pencilSlope1302 y).mulVecLin=
          LinearMap.ker (rawP1302 z).mulVecLin) := by
  apply pencil_generic_of_base1302 (physicalP0_1302 b k) (basePencilPivot1225 (by omega))
    pencilSlope1302 pencilSlope_inj1302 (pencilY1302 h) ?_
    (physicalP0_surj1302 h) (base_pencil_pair_injective1302 h)
    (physicalP0_native_kernel1302 h) (physicalP0_pivots1302 h)
  simp [Fintype.card_sum,Fintype.card_prod]
  omega

#print axioms generic_pencil_real_pair_frame_roster1302
end
end RectangularH3.Four.V24
