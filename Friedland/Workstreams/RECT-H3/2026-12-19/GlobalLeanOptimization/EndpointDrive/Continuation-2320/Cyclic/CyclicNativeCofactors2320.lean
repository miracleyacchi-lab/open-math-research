import CyclicNativeRawGuard2320
import CyclicCofactorRaw2320

namespace RectangularH3.G29OneTarget
open Matrix
open scoped BigOperators

abbrev EIdx2320 (i : Fin 25) := Fin (M (ownerNext2320 i).val)
abbrev IIdx2320 (i : Fin 25) := Fin (K (ownerNext2320 i).val)
abbrev JIdx2320 (i : Fin 25) := Fin (d i.val)

theorem own_split_size2320 (i : Fin 25) : K (ownerNext2320 i).val + d i.val = M i.val := by
  have hM := (cyclic_dimensions i).1
  have hn := (cyclic_dimensions (ownerNext2320 i)).1
  change M (next i.val)=24 ∨ M (next i.val)=25 at hn
  change K (next i.val)+d i.val=M i.val
  unfold K d
  omega

def ownSplit2320 (i : Fin 25) : IIdx2320 i ⊕ JIdx2320 i ≃ Fin (M i.val) :=
  finSumFinEquiv.trans (finCongr (own_split_size2320 i))

def pivotRows2320 (i : Fin 25) : EIdx2320 i ⊕ IIdx2320 i ≃ Fin 47 :=
  finSumFinEquiv.trans (finCongr (yBankSize2320 i))

def firstOwn2320 (i : Fin 25) : YChoice2320 i :=
  Function.Embedding.inl.trans (ownSplit2320 i).toEmbedding

def ynMatrix2320 {R : Type*} (Y : Fin 608 → Fin 47 → R) (i : Fin 25) :
    Matrix (EIdx2320 i ⊕ IIdx2320 i) (EIdx2320 i) R :=
  fun k j => Y (nativeLabel (ownerNext2320 i) j) (pivotRows2320 i k)

def yiPivotMatrix2320 {R : Type*} (Y : Fin 608 → Fin 47 → R) (i : Fin 25) :
    Matrix (EIdx2320 i ⊕ IIdx2320 i) (IIdx2320 i) R :=
  fun k j => Y (nativeLabel i (ownSplit2320 i (.inl j))) (pivotRows2320 i k)

def yiFreeMatrix2320 {R : Type*} (Y : Fin 608 → Fin 47 → R) (i : Fin 25) :
    Matrix (EIdx2320 i ⊕ IIdx2320 i) (JIdx2320 i) R :=
  fun k j => Y (nativeLabel i (ownSplit2320 i (.inr j))) (pivotRows2320 i k)

def nativePivot2320 {R : Type*} (Y : Fin 608 → Fin 47 → R) (i : Fin 25) :=
  pivotBank2320 (ynMatrix2320 Y i) (yiPivotMatrix2320 Y i)

def nativeWeight2320 {R : Type*} [CommRing R] (Y : Fin 608 → Fin 47 → R)
    (i : Fin 25) (w : JIdx2320 i → R) (j : Fin (M i.val)) : R :=
  cofactorOwn2320 (nativePivot2320 Y i) (yiFreeMatrix2320 Y i) w ((ownSplit2320 i).symm j)

def nativeCompensation2320 {R : Type*} [CommRing R] (Y : Fin 608 → Fin 47 → R)
    (i : Fin 25) (w : JIdx2320 i → R) (j : EIdx2320 i) : R :=
  cofactorPivot2320 (nativePivot2320 Y i) (yiFreeMatrix2320 Y i) w (.inl j)

/-- The exact original coordinates of Y_i times the cofactor column lie
in the actual successor Y-bank span before any projection. -/
theorem native_cofactor_relation2320 {R : Type*} [CommRing R]
    (Y : Fin 608 → Fin 47 → R) (i : Fin 25) (w : JIdx2320 i → R) (l : Fin 47) :
    (∑ j, Y (nativeLabel (ownerNext2320 i) j) l * nativeCompensation2320 Y i w j) +
      (∑ j, Y (nativeLabel i j) l * nativeWeight2320 Y i w j) = 0 := by
  let k := (pivotRows2320 i).symm l
  have hh := congrFun
    (cofactor_native_relation2320 (ynMatrix2320 Y i) (yiPivotMatrix2320 Y i) (yiFreeMatrix2320 Y i) w) k
  change ((ynMatrix2320 Y i).mulVec _ k + (Matrix.fromCols (yiPivotMatrix2320 Y i)
    (yiFreeMatrix2320 Y i)).mulVec _ k) = 0 at hh
  have h1 : (ynMatrix2320 Y i).mulVec (fun j => nativeCompensation2320 Y i w j) k =
      ∑ j, Y (nativeLabel (ownerNext2320 i) j) l * nativeCompensation2320 Y i w j := by
    change (∑ j, Y (nativeLabel (ownerNext2320 i) j) (pivotRows2320 i k) *
        nativeCompensation2320 Y i w j) = _
    simp only [k, Equiv.apply_symm_apply]
  have h2 : (Matrix.fromCols (yiPivotMatrix2320 Y i) (yiFreeMatrix2320 Y i)).mulVec
      (cofactorOwn2320 (nativePivot2320 Y i) (yiFreeMatrix2320 Y i) w) k =
      ∑ j, Y (nativeLabel i j) l * nativeWeight2320 Y i w j := by
    rw [← (ownSplit2320 i).sum_comp]
    change (∑ j, (Matrix.fromCols (yiPivotMatrix2320 Y i) (yiFreeMatrix2320 Y i)) k j *
      cofactorOwn2320 (nativePivot2320 Y i) (yiFreeMatrix2320 Y i) w j) = _
    apply Finset.sum_congr rfl
    intro j _
    rcases j with j|j <;> simp only [Matrix.fromCols, Matrix.of_apply, yiPivotMatrix2320,
      yiFreeMatrix2320, nativeWeight2320, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply,
      k, Equiv.apply_symm_apply]
  exact congrArg₂ (·+·) h1.symm h2.symm |>.trans hh

/-- The actual raw polynomial is an original Y minor. Each such guard
is nonzero (not an assumption about a chosen quotient pivot). -/
theorem native_pivot_injective2320 (t : RawYZ2320 → ℂ) (ht : G29RawFrame2320 t)
    (i : Fin 25) :
    Function.Injective (nativePivot2320 (fun q l => t (rawYIndex2320 q l)) i).mulVec := by
  have h := Fintype.linearIndependent_iff.mp (ht.1 i (firstOwn2320 i))
  intro u v hu
  let w := u-v
  have hw : (nativePivot2320 (fun q l => t (rawYIndex2320 q l)) i).mulVec w = 0 := by
    rw [show w=u-v from rfl,Matrix.mulVec_sub,hu,sub_self]
  have hz : (∑ j, w j • (fun l => t (rawYIndex2320 (yLabels2320 i (firstOwn2320 i) j) l))) = 0 := by
    funext l
    have hv := congrFun hw ((pivotRows2320 i).symm l)
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.zero_apply, Pi.smul_apply,
      smul_eq_mul] at hv ⊢
    rw [← hv]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
    rcases j with j|j <;> simp [nativePivot2320, pivotBank2320, ynMatrix2320,
      yiPivotMatrix2320, yLabels2320, twoNative2320, Matrix.fromCols, firstOwn2320]
  apply sub_eq_zero.mp
  funext j
  exact h w hz j

#print axioms native_cofactor_relation2320
#print axioms native_pivot_injective2320
end RectangularH3.G29OneTarget
