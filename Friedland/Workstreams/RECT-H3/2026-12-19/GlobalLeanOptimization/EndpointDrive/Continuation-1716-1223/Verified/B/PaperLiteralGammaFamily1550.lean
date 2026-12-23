import PaperGammaMovementRank1405
import SharedSpineSchubertRawPairPivot
import Mathlib.Algebra.MvPolynomial.Eval

namespace RectangularH3.PaperPencil
open Matrix Module LinearMap RectangularH3.SharedSpine
noncomputable section

/-- The original simultaneous pair/Gamma equations before choosing a
quotient or any kernel coordinates. The first block contains the
complete raw pair-normal constraint for each original label, and the
second block is exactly Gamma F=0 with the same label ordering. -/
def paperLiteralGamma1550 {K O : Type} [CommRing K] {a b r : ℕ}
    (x : Fin r→Fin a→K) (y : Fin r→Fin b→K) (Γ : Matrix O (Fin r) K) :
    Matrix ((Fin r×MarkPairArm a b r)⊕(O×(Fin a×Fin b))) (Fin r×(Fin a×Fin b)) K :=
  fun row col=>match row with
  | .inl (i,t) => if col.1=i then rawPairNormalConstraint x y i t col.2 else 0
  | .inr (o,t) => if col.2=t then Γ o col.1 else 0

theorem paperLiteralGamma_map1550 {K L O : Type} [CommRing K] [CommRing L] {a b r : ℕ}
    (x : Fin r→Fin a→K) (y : Fin r→Fin b→K) (Γ : Matrix O (Fin r) K)
    (f : K→+*L) :
    (paperLiteralGamma1550 x y Γ).map f=
      paperLiteralGamma1550 (fun i j=>f (x i j)) (fun i j=>f (y i j)) (Γ.map f) := by
  ext row col
  rcases row with ⟨i,t⟩|⟨o,t⟩
  · by_cases hi : col.1=i
    · have h := congrArg (fun A : Matrix (MarkPairArm a b r) (Fin a×Fin b) L=>A t col.2)
          (rawPairNormalConstraint_map x y i f)
      simpa only [paperLiteralGamma1550,Matrix.map_apply,if_pos hi] using h
    · simp [paperLiteralGamma1550,hi]
  · by_cases ht : col.2=t <;> simp [paperLiteralGamma1550,ht]

theorem paperLiteralGamma_mulVec1550 {K O : Type} [CommRing K] {a b r : ℕ}
    (x : Fin r→Fin a→K) (y : Fin r→Fin b→K) (Γ : Matrix O (Fin r) K)
    (F : Fin r×(Fin a×Fin b)→K) :
    paperLiteralGamma1550 x y Γ *ᵥ F=0 ↔
      (∀i,rawPairNormalConstraint x y i *ᵥ(fun t=>F (i,t))=0) ∧
      ∀o t,∑i,Γ o i*F (i,t)=0 := by
  classical
  have hpair (i : Fin r) (t : MarkPairArm a b r) :
      (paperLiteralGamma1550 x y Γ *ᵥ F) (.inl (i,t)) =
        (rawPairNormalConstraint x y i*ᵥ(fun j=>F (i,j))) t := by
    simp only [Matrix.mulVec,dotProduct,paperLiteralGamma1550,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp [ite_mul,Finset.sum_ite_eq']
  have hΓ (o : O) (t : Fin a×Fin b) :
      (paperLiteralGamma1550 x y Γ *ᵥ F) (.inr (o,t))=∑i,Γ o i*F (i,t) := by
    simp [Matrix.mulVec,dotProduct,paperLiteralGamma1550,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_eq']
  constructor
  · intro h
    refine ⟨fun i=>funext fun t=>(hpair i t).symm.trans (congrFun h (.inl (i,t))),?_⟩
    intro o t
    exact (hΓ o t).symm.trans (congrFun h (.inr (o,t)))
  · rintro ⟨hP,hG⟩
    funext row
    rcases row with ⟨i,t⟩|⟨o,t⟩
    · exact (hpair i t).trans (congrFun (hP i) t)
    · exact (hΓ o t).trans (hG o t)

/-- Actual equality of the original simultaneous kernel and the
Gamma-kernel over the original physical conormal subspaces. This
is the concrete matrix family used for simultaneous maximum/minimum
rank selection, rather than a parameter table of independently
chosen K_i. -/
theorem paperLiteralGamma_kernel_equiv1550 {O : Type} [Fintype O] {a b r : ℕ}
    (x : Fin r→Fin a→ℂ) (y : Fin r→Fin b→ℂ) (Γ : Matrix O (Fin r) ℂ) :
    let K (i : Fin r) := LinearMap.ker (rawPairNormalConstraint x y i).mulVecLin
    Nonempty (LinearMap.ker (paperLiteralGamma1550 x y Γ).mulVecLin ≃ₗ[ℂ]
        LinearMap.ker (paperGammaMap1405 K Γ)) := by
  classical
  let K (i : Fin r) := LinearMap.ker (rawPairNormalConstraint x y i).mulVecLin
  let L := LinearMap.ker (paperLiteralGamma1550 x y Γ).mulVecLin
  let R := LinearMap.ker (paperGammaMap1405 K Γ)
  have hr (F : L) : (∀i,rawPairNormalConstraint x y i *ᵥ(fun t=>F.val (i,t))=0) ∧
      ∀o t,∑i,Γ o i*F.val (i,t)=0 := (paperLiteralGamma_mulVec1550 x y Γ F.val).mp (LinearMap.mem_ker.mp F.property)
  let out (F : L) : ∀i,K i := fun i=>⟨fun t=>F.val (i,t),(hr F).1 i⟩
  have toR (F : L) : out F∈R := by
    apply LinearMap.mem_ker.mpr
    funext o t
    change (∑i,Γ o i • (out F i).val) t=0
    simpa [Finset.sum_apply,out] using (hr F).2 o t
  let inv (F : R) : Fin r×(Fin a×Fin b)→ℂ := fun ij=>(F.val ij.1).val ij.2
  have invL (F : R) : inv F∈L := by
    apply LinearMap.mem_ker.mpr
    apply (paperLiteralGamma_mulVec1550 x y Γ _).mpr
    refine ⟨fun i=>(F.val i).property,?_⟩
    intro o t
    have hh := congrFun (congrFun (LinearMap.mem_ker.mp F.property) o) t
    simpa [paperGammaMap1405,Finset.sum_apply,inv] using hh
  exact ⟨{
    toFun := fun F=>⟨out F,toR F⟩
    invFun := fun F=>⟨inv F,invL F⟩
    left_inv := by intro F; apply Subtype.ext; funext ij; cases ij; rfl
    right_inv := by intro F; apply Subtype.ext; funext i; apply Subtype.ext; rfl
    map_add' := by intro F G; apply Subtype.ext; funext i; apply Subtype.ext; rfl
    map_smul' := by intro k F; apply Subtype.ext; funext i; apply Subtype.ext; rfl }⟩

#print axioms paperLiteralGamma_map1550
#print axioms paperLiteralGamma_mulVec1550
#print axioms paperLiteralGamma_kernel_equiv1550
end
end RectangularH3.PaperPencil
