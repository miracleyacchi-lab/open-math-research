import SplitAffineRank155
import SplitSeed155

namespace RectangularH3.SmallWide.SplitReverse153
open Matrix Module Submodule
open scoped Matrix
noncomputable section

/-- At a reverse step the seed's incoming coefficient projection is
prescribed first, and is unchanged by the eventual raw owner selection.
Its kernel used to define the packet coefficients is thus the actual
kernel of the final owner, not a generic substitute. -/
theorem actual_reverse_step
    {F M U I K T G : Type*} [Field F] [Infinite F]
    [Fintype M] [Fintype U] [Fintype I] [Fintype K] [Fintype T] [Fintype G]
    {J : G → Type*} [∀ g,Fintype (J g)]
    (A : Matrix T M F) (B : Matrix K M F) (H : Matrix M U F)
    (hA : Function.Surjective A.mulVec) (hAH : A*H=0)
    (hBH : Function.Surjective (B*H).mulVec)
    (P : Matrix T I F) (hP : Function.Surjective P.mulVec)
    (hdim : Fintype.card I≤Fintype.card M)
    (onto : Matrix K I F) (honto : Function.Surjective onto.mulVec)
    (S : G → Submodule F (K→F)) (C₀ : ∀ g,Matrix I (J g) F)
    (hC : ∀ g,Function.Injective (C₀ g).mulVec)
    (hsize : ∀ g,finrank F (S g)+Fintype.card (J g)≤Fintype.card K) :
    ∃ Y : Matrix M I F, A*Y=P ∧ Function.Injective Y.mulVec ∧
      Function.Surjective (B*Y).mulVec ∧ ∀ g,
      finrank F (S g ⊔ ((B*Y)*C₀ g).mulVecLin.range : Submodule F (K→F)) =
        finrank F (S g)+Fintype.card (J g) := by
  classical
  have hd : finrank F P.mulVecLin.ker≤finrank F A.mulVecLin.ker := by
    have hP' := P.mulVecLin.finrank_range_add_finrank_ker
    have hA' := A.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hP,finrank_top,Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at hP'
    rw [LinearMap.range_eq_top.mpr hA,finrank_top,Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at hA'
    omega
  obtain ⟨W,hW,hi⟩ := lift_fullspark_seed_of_dimensions A.mulVecLin P.mulVecLin hA hP hd
  let Y₀ := LinearMap.toMatrix' W
  have hY : A*Y₀=P := by
    apply Matrix.toLin'.injective
    change (A*Y₀).mulVecLin=P.mulVecLin
    rw [Matrix.mulVecLin_mul]
    change A.mulVecLin.comp (Matrix.toLin' (LinearMap.toMatrix' W))=P.mulVecLin
    simpa only [Matrix.toLin'_toMatrix'] using hW
  have hiY : Function.Injective Y₀.mulVec := by
    intro x y hxy
    apply hi
    rw [← LinearMap.toMatrix'_mulVec W x, ← LinearMap.toMatrix'_mulVec W y]
    exact hxy
  obtain ⟨Z,hp,hy,hb,hr⟩ :=
    reverse_affine_slot_rank A B H hAH hBH Y₀ hiY onto honto S C₀ hC hsize
  exact ⟨Y₀+H*Z,hp.trans hY,hy,hb,hr⟩

#print axioms actual_reverse_step
end
end RectangularH3.SmallWide.SplitReverse153
