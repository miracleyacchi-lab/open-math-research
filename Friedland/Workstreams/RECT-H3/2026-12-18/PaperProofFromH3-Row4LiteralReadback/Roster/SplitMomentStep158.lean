import SplitAmbientSeed158

namespace RectangularH3.SmallWide.Split158
open Matrix Module Submodule RectangularH3.SmallWide.SplitReverse153
open scoped Matrix
noncomputable section
variable {F : Type*} [Field F]

def momentSeed {n k : ℕ} (x : Fin n → F) : Matrix (Fin k) (Fin n) F :=
  fun i j => x j ^ i.val

theorem momentSeed_onto {n k : ℕ} (x : Fin n → F) (hx : Function.Injective x) (h : k≤n) :
    Function.Surjective (momentSeed (k:=k) x).mulVec := by
  classical
  let e := Fin.castLEEmb h
  let P := momentSeed (k:=k) x
  let E : Matrix (Fin n) (Fin k) F := fun i j => if i=e j then 1 else 0
  have hE : P*E=P.submatrix id e := by
    ext i j
    change (∑ t : Fin n, P i t * (if t=e j then 1 else 0)) = P i (e j)
    simp [mul_ite]
  have hP : (P.submatrix id e).det≠0 := by
    have he : P.submatrix id e = (Matrix.vandermonde (x ∘ e))ᵀ := rfl
    rw [he,Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (hx.comp e.injective)
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hP.isUnit)
  intro y
  obtain ⟨v,hv⟩ := hs y
  exact ⟨E.mulVec v,(Matrix.mulVec_mulVec _ _ _).trans (hE.symm ▸ hv)⟩

/-- The paired receiver induction uses a fixed literal moment kernel
for this donor, and the true quotient of the current successor. -/
theorem actual_reverse_moment_step [Infinite F] {m u n k : ℕ} {G : Type*} [Fintype G]
    {J : G → Type*} [∀ g,Fintype (J g)]
    (B : Matrix (Fin k) (Fin m) F) (H : Matrix (Fin m) (Fin u) F)
    (hH : Function.Injective H.mulVec) (hBH : Function.Surjective (B*H).mulVec)
    (x : Fin n → F) (hx : Function.Injective x)
    (hsrc : m-u≤n) (hdim : n≤m) (hrcv : k≤n)
    (S : G → Submodule F (Fin k→F)) (C₀ : ∀ g,Matrix (Fin n) (J g) F)
    (hC : ∀ g,Function.Injective (C₀ g).mulVec)
    (hsize : ∀ g,finrank F (S g)+Fintype.card (J g)≤k) :
    ∃ (A : Matrix (Fin (m-u)) (Fin m) F) (Y : Matrix (Fin m) (Fin n) F),
      Function.Surjective A.mulVec ∧ A*H=0 ∧ A*Y=momentSeed x ∧
      Function.Injective Y.mulVec ∧ Function.Surjective (B*Y).mulVec ∧ ∀ g,
      finrank F (S g ⊔ ((B*Y)*C₀ g).mulVecLin.range : Submodule F (Fin k→F)) =
        finrank F (S g)+Fintype.card (J g) := by
  obtain ⟨A,hA,hAH⟩ := quotient_of_raw_owner H hH
  obtain ⟨Y,hY,hi,hb,hr⟩ := actual_reverse_step A B H hA hAH hBH (momentSeed x)
    (momentSeed_onto x hx hsrc) (by simpa using hdim) (momentSeed x)
    (momentSeed_onto x hx hrcv) S C₀ hC (fun g => by simpa using hsize g)
  exact ⟨A,Y,hA,hAH,hY,hi,hb,hr⟩

#print axioms actual_reverse_moment_step
end
end RectangularH3.SmallWide.Split158
