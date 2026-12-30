import FAV24SlotRecipes2039

open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section

/-- Every true cofactor source vector with its prescribed selected
coordinates equals the determinant times the normalized actual kernel.
This comparison uses uniqueness in the *same* physical quotient. -/
theorem normalizedKernel_scale_unique2039 {m k d : ℕ}
    (Z : Matrix (Fin m) (Fin k) ℂ) (h : Packet.Spark Z)
    (e : Fin k ⊕ Fin d ≃ Fin m) (j : Fin d) (scalar : ℂ)
    (w : Fin m → ℂ) (kill : Matrix.vecMul w Z=0)
    (value : ∀t,w (e (.inr t))=if t=j then scalar else 0) :
    w=(fun i=>scalar*normalizedKernel2039 Z e j i) := by
  obtain ⟨x,hx,uniq⟩ := Packet.kernel_assignment Z h e
    (fun t=>if t=j then scalar else 0)
  have wgood : Matrix.vecMul w Z=0 ∧
      w ∘ Packet.outPart e=(fun t=>if t=j then scalar else 0) := by
    exact ⟨kill,funext value⟩
  let u := normalizedKernel2039 Z e j
  have hu := normalizedKernel2039_valid Z h e j
  have ugood : Matrix.vecMul (fun i=>scalar*u i) Z=0 ∧
      (fun i=>scalar*u i) ∘ Packet.outPart e=(fun t=>if t=j then scalar else 0) := by
    constructor
    · ext z
      change (∑ i,scalar*u i*Z i z) = 0
      have eq : (∑ i,scalar*u i*Z i z)=scalar*(∑i,u i*Z i z) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [eq]
      have h := congrFun hu.1 z
      change (∑i,u i*Z i z)=0 at h
      rw [h,mul_zero]
    · funext t
      change scalar*u (e (.inr t))=(if t=j then scalar else 0)
      have eq := hu.2 t
      change u (e (.inr t))=if t=j then 1 else 0 at eq
      rw [eq]
      split <;> simp
  exact (uniq w wgood).trans (uniq _ ugood).symm

/-- Actual complement owner rows and all actual next-owner rows form
a square nonsingular basis whenever the original successor quotient is
Spark. No independent basis is substituted for either owner. -/
theorem packetComplementUnit2039 {b m s d : ℕ}
    (Y : Matrix (Fin m) (Fin b) ℂ) (U : Matrix (Fin s) (Fin b) ℂ)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ)
    (quot : Packet.QuotientSplit U F)
    (Ur : Function.Surjective U.mulVec)
    (spark : Packet.Spark (Y*F))
    (e : Fin (b-s) ⊕ Fin d ≃ Fin m)
    (E : Fin b ≃ Fin (b-s) ⊕ Fin s) :
    IsUnit (Matrix.of (fun i j=>Sum.elim (fun t=>Y (e (.inl t)) j)
      (fun t=>U t j) (E i))) := by
  classical
  let V : Matrix (Fin (b-s)) (Fin b) ℂ := fun i=>Y (e (.inl i))
  let M : Matrix (Fin b) (Fin b) ℂ := fun i j=>Sum.elim
    (fun t=>V t j) (fun t=>U t j) (E i)
  change IsUnit M
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro target
  obtain ⟨x,hx⟩ := Ur (fun i=>target (E.symm (.inr i)))
  have eq : V*F=(Y*F).submatrix (Packet.inPart e) id := by
    ext i j
    rfl
  have uni : IsUnit (V*F) := by rw [eq]; exact spark (Packet.inPart e)
  obtain ⟨δ,hδ⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr uni
    (fun i=>target (E.symm (.inl i)) - V.mulVec x i)
  refine ⟨x+F.mulVec δ,?_⟩
  ext i
  have read (A : Fin b→ℂ) : M.mulVec A i =
      Sum.elim (V.mulVec A) (U.mulVec A) (E i) := by
    cases h : E i <;> simp [M,Matrix.mulVec,dotProduct,h]
  rw [read,Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    quot.killed,hδ,hx]
  cases h : E i with
  | inl j =>
    have h' : E.symm (.inl j)=i := by rw [←h,Equiv.symm_apply_apply]
    change V.mulVec x j + (target (E.symm (.inl j))-V.mulVec x j)=target i
    rw [h']
    ring
  | inr j =>
    have h' : E.symm (.inr j)=i := by rw [←h,Equiv.symm_apply_apply]
    change target (E.symm (.inr j))+(0:Matrix (Fin s) (Fin (b-s)) ℂ).mulVec δ j=target i
    simp [h']

#print axioms normalizedKernel_scale_unique2039
#print axioms packetComplementUnit2039
end
end RectangularH3.FA2039S
