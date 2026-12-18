import SplitChain155
import Mathlib.LinearAlgebra.Vandermonde

namespace RectangularH3.SmallWide.Split158
open Matrix Module Submodule
noncomputable section
variable {F : Type*} [Field F]

/-- Build an actual source quotient of the already chosen owner, not
merely an arbitrary projection with the correct output dimension. -/
theorem quotient_of_raw_owner {m u : ℕ} (H : Matrix (Fin m) (Fin u) F)
    (hH : Function.Injective H.mulVec) :
    ∃ A : Matrix (Fin (m-u)) (Fin m) F, Function.Surjective A.mulVec ∧ A*H=0 := by
  let S := H.mulVecLin.range
  have hs : finrank F S = u := by
    rw [show S=H.mulVecLin.range by rfl,LinearMap.finrank_range_of_inj hH,
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hq : finrank F ((Fin m → F) ⧸ S)=m-u := by
    have h := S.finrank_quotient_add_finrank
    rw [hs,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
    omega
  let e : ((Fin m → F) ⧸ S) ≃ₗ[F] (Fin (m-u) → F) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin])
  let f := e.toLinearMap.comp S.mkQ
  let A := LinearMap.toMatrix' f
  refine ⟨A,?_,?_⟩
  · intro x
    obtain ⟨z,hz⟩ := (e.surjective.comp S.mkQ_surjective) x
    exact ⟨z,(LinearMap.toMatrix'_mulVec f z).trans hz⟩
  · apply Matrix.toLin'.injective
    change (A*H).mulVecLin = (0 : Matrix (Fin (m-u)) (Fin u) F).mulVecLin
    rw [Matrix.mulVecLin_mul]
    change (Matrix.toLin' (LinearMap.toMatrix' f)).comp H.mulVecLin = _
    rw [Matrix.toLin'_toMatrix',show (0 : Matrix (Fin (m-u)) (Fin u) F).mulVecLin=0 from map_zero Matrix.toLin']
    apply LinearMap.ext
    intro z
    have hz : H.mulVecLin z ∈ S := ⟨z,rfl⟩
    have he := (Submodule.Quotient.mk_eq_zero S).mpr hz
    change e (S.mkQ (H.mulVecLin z))=0
    rw [show S.mkQ (H.mulVecLin z)=0 from he]
    simp

/-- Distinct nodes provide all prescribed square complementary minors
of the projected coefficient seed.  This is independent of the raw
owner realizing the projection. -/
theorem seed_pivot_ne {n k : ℕ} (x : Fin n → F) (hx : Function.Injective x)
    (e : Fin k ↪ Fin n) :
    (((Matrix.of fun (i : Fin n) (j : Fin k) => x i ^ j.val).submatrix e id : Matrix (Fin k) (Fin k) F)).det≠0 := by
  change (Matrix.vandermonde (x ∘ e)).det≠0
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (hx.comp e.injective)

#print axioms quotient_of_raw_owner
#print axioms seed_pivot_ne
end
end RectangularH3.SmallWide.Split158
