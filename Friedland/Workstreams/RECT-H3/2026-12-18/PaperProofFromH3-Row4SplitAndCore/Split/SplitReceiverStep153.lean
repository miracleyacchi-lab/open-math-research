import SplitReverse153
import Mathlib.Data.Fintype.EquivFin

namespace RectangularH3.SmallWide.SplitReverse153

open Matrix MvPolynomial
open scoped Matrix
noncomputable section

def pickCoords {F J Q : Type*} [Field F] (e : J ↪ Q) :
    (Q → F) →ₗ[F] (J → F) where
  toFun x := x ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pickCoords_onto {F J Q : Type*} [Field F] (e : J ↪ Q) :
    Function.Surjective (pickCoords (F:=F) e) := by
  classical
  intro v
  let f : Q → F := fun q => if h : ∃ j : J, e j = q then v (Classical.choose h) else 0
  refine ⟨f,funext fun j => ?_⟩
  change f (e j) = v j
  have h : ∃ i : J, e i=e j := ⟨j,rfl⟩
  simp only [f,dif_pos h]
  exact congrArg v (e.injective (Classical.choose_spec h))

/-- Physical one-owner step of SPLIT_LADDER §4: a full successor quotient
is held fixed, while this owner's normalized coefficient lists add their
full dimension in each existing receiver slot quotient at once.
Coordinates in all quotient spaces are fixed before choosing the owner. -/
theorem reverse_owner_step
    {F M T I K G : Type*} [Field F] [Infinite F]
    [AddCommGroup M] [Module F M] [AddCommGroup T] [Module F T]
    [Fintype I] [DecidableEq I] [Fintype K] [Fintype G]
    {J Q : G → Type*} [∀ g,Fintype (J g)] [∀ g,Fintype (Q g)]
    (U : Submodule F M) (A : M →ₗ[F] T) (B : M →ₗ[F] (K → F))
    (hA : A.comp U.subtype = 0) (hB : Function.Surjective (B.comp U.subtype))
    (Y₀ : (I → F) →ₗ[F] M)
    (π : ∀ g,(K → F) →ₗ[F] (Q g → F))
    (hπ : ∀ g,Function.Surjective (π g))
    (C₀ : ∀ g,Matrix I (J g) F) (hC : ∀ g,Function.Injective (C₀ g).mulVec)
    (hsize : ∀ g,Fintype.card (J g) ≤ Fintype.card (Q g))
    {D₀ : MvPolynomial (K×I) F} (hD₀ : D₀≠0) :
    ∃ Y : (I → F) →ₗ[F] M, A.comp Y = A.comp Y₀ ∧
      (∀ x,Y x-Y₀ x ∈ U) ∧
      eval (fun v => LinearMap.toMatrix' (B.comp Y) v.1 v.2) D₀ ≠ 0 ∧
      ∀ g,Function.Injective ((π g).comp (B.comp (Y.comp (C₀ g).mulVecLin))) := by
  classical
  let e (g : G) : J g ↪ Q g := Classical.choice (Function.Embedding.nonempty_of_card_le (hsize g))
  let R g := LinearMap.toMatrix' ((pickCoords (e g)).comp (π g))
  have hR (g : G) : Function.Surjective (R g).mulVec := by
    intro x
    obtain ⟨y,hy⟩ := ((pickCoords_onto (F:=F) (e g)).comp (hπ g)) x
    exact ⟨y,by simpa [R] using hy⟩
  obtain ⟨z,hz,hslot⟩ := common_slots R C₀ hR hC hD₀
  let D : Matrix K I F := Matrix.of fun k i => z (k,i)
  obtain ⟨Y,hY,hB',hfix⟩ := vary_owner_projection U A B hA hB Y₀ D.mulVecLin
  refine ⟨Y,hY,hfix,?_,?_⟩
  · rw [hB']
    change eval (fun (v : K × I) => LinearMap.toMatrix' (Matrix.toLin' D) v.1 v.2) D₀ ≠ 0
    rw [LinearMap.toMatrix'_toLin']
    exact hz
  · intro g x y hxy
    apply hslot g
    have hh (v : J g → F) :
        (R g * D * C₀ g).mulVec v =
          pickCoords (e g) (π g (B (Y ((C₀ g).mulVec v)))) := by
      have hb (u : I → F) : B (Y u) = D.mulVec u := DFunLike.congr_fun hB' u
      rw [← Matrix.mulVec_mulVec v (R g*D) (C₀ g),
        ← Matrix.mulVec_mulVec ((C₀ g).mulVec v) (R g) D, ← hb]
      exact LinearMap.toMatrix'_mulVec _ _
    change π g (B (Y ((C₀ g).mulVec x))) = π g (B (Y ((C₀ g).mulVec y))) at hxy
    exact (hh x).trans ((congrArg (pickCoords (e g)) hxy).trans (hh y).symm)

#print axioms reverse_owner_step
end
end RectangularH3.SmallWide.SplitReverse153
