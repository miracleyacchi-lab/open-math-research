import SplitReservedSuccessor170
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace RectangularH3.SmallWide.Split171
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split161
open RectangularH3.SmallWide.Split162 RectangularH3.SmallWide.Split170
noncomputable section

variable {b s t m : ℕ}

private theorem head_perm_data
    (E E' : Fin s ⊕ Fin (b-s) ≃ Fin b)
    (he : ∀ j,outPart E' j=outPart E j) :
    ∃ p : Equiv.Perm (Fin s),∀ i,E' (.inl i)=E (.inl (p i)) := by
  classical
  have h (i : Fin s) : ∃ j : Fin s,E' (.inl i)=E (.inl j) := by
    obtain ⟨k,hk⟩ := E.surjective (E' (.inl i))
    rcases k with k|k
    · exact ⟨k,hk.symm⟩
    · have hk' : E' (.inr k)=E (.inr k) := he k
      have hbad := E'.injective (hk'.trans hk)
      cases hbad
  choose p hp using h
  have hi : Function.Injective p := by
    intro i j hij
    apply Sum.inl.inj
    apply E'.injective
    rw [hp,hp,hij]
  let e : Equiv.Perm (Fin s) := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi)
  exact ⟨e,hp⟩

private theorem frozen_rest_zero
    (E E' : Fin s ⊕ Fin (b-s) ≃ Fin b)
    (he : ∀ j,outPart E' j=outPart E j) :
    restBlock E (coordHead (b:=b) (s:=s) E')=0 := by
  ext i j
  have h : E' (.inr j)=E (.inr j) := he j
  change (if E' (.inl i)=E (.inr j) then (1:ℂ) else 0)=0
  rw [← h]
  simp [E'.injective.eq_iff]

/-- The raw head may be reordered at a local witness while the ordered
frozen pivot chart E in the polynomial is unchanged. The literal E
projection is scaled by the nonzero determinant of its permutation
pivot, not replaced by a separate chart. -/
theorem frozen_literal_projection_scale
    (E E' : Fin s ⊕ Fin (b-s) ≃ Fin b)
    (he : ∀ j,outPart E' j=outPart E j) :
    let U := coordHead (b:=b) (s:=s) E'
    let δ := (pivotBlock E U).det
    δ≠0 ∧ literalHeadQuotient (b:=b) (s:=s) E U =
      δ • literalHeadQuotient (b:=b) (s:=s) E (coordHead (b:=b) (s:=s) E) := by
  let U := coordHead (b:=b) (s:=s) E'
  let A := pivotBlock E U
  obtain ⟨p,hp⟩ := head_perm_data E E' he
  have hr (i j : Fin s) : A i j=if p i=j then 1 else 0 := by
    change (if E' (.inl i)=E (.inl j) then (1:ℂ) else 0)=_
    rw [hp]
    simp [E.injective.eq_iff]
  have hmul (v : Fin s→ℂ) (i : Fin s) : A.mulVec v i=v (p i) := by
    change (∑ j,A i j*v j)=_
    simp only [hr,ite_mul,one_mul,zero_mul]
    rw [Fintype.sum_eq_single (p i)]
    · simp
    · intro j hj
      simp [Ne.symm hj]
  have hSur : Function.Surjective A.mulVec := by
    intro v
    refine ⟨v ∘ p.symm,funext fun i => ?_⟩
    rw [hmul]
    exact congrArg v (p.symm_apply_apply i)
  have hA : A.det≠0 :=
    ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_surjective_iff_isUnit.mp hSur)).ne_zero
  refine ⟨hA,?_⟩
  have hB := frozen_rest_zero E E' he
  have hB₀ := frozen_rest_zero E E (fun _ => rfl)
  have hA₀ := coordHead_pivot (b:=b) (s:=s) E
  ext i j
  obtain ⟨k,rfl⟩ := E.surjective i
  change clearedHead A (restBlock E U) (E.symm (E k)) j=
    A.det*clearedHead (pivotBlock E (coordHead (b:=b) (s:=s) E))
      (restBlock E (coordHead (b:=b) (s:=s) E)) (E.symm (E k)) j
  rw [E.symm_apply_apply,hB,hB₀,hA₀]
  rcases k with k|k
  · change (-(A.adjugate*(0 : Matrix (Fin s) (Fin (b-s)) ℂ))) k j =
      A.det*(-((1 : Matrix (Fin s) (Fin s) ℂ).adjugate*(0 : Matrix (Fin s) (Fin (b-s)) ℂ))) k j
    simp
  · change (A.det • (1 : Matrix (Fin (b-s)) (Fin (b-s)) ℂ)) k j =
      A.det*((1 : Matrix (Fin s) (Fin s) ℂ).det • (1 : Matrix (Fin (b-s)) (Fin (b-s)) ℂ)) k j
    simp [smul_eq_mul]

/-- Joint projection remains onto under the literal frozen chart.
The nonzero scalar is absorbed in the input lift, not into the
polynomial or the caller's intended donor seed. -/
theorem frozen_literal_pair_onto
    (E E' : Fin s ⊕ Fin (b-s) ≃ Fin b)
    (D : Fin t ⊕ Fin (b-t) ≃ Fin b)
    (he : ∀ j,outPart E' j=outPart E j)
    (disj : ∀ i j,outPart E i≠outPart D j) :
    Function.Surjective (fun x : Fin b→ℂ =>
      (vecMul x (literalHeadQuotient (b:=b) (s:=s) E (coordHead (b:=b) (s:=s) E')),
        vecMul x (literalHeadQuotient (b:=b) (s:=t) D (coordHead (b:=b) (s:=t) D)))) := by
  let U := coordHead (b:=b) (s:=s) E'
  let H := literalHeadQuotient (b:=b) (s:=s) E U
  let H₀ := literalHeadQuotient (b:=b) (s:=s) E (coordHead (b:=b) (s:=s) E)
  let F := literalHeadQuotient (b:=b) (s:=t) D (coordHead (b:=b) (s:=t) D)
  let δ := (pivotBlock E U).det
  have ⟨hδ,hscale⟩ := frozen_literal_projection_scale E E' he
  change H=δ • H₀ at hscale
  change δ≠0 at hδ
  intro y
  obtain ⟨x,hx⟩ := two_coordinate_quotients_onto (b:=b) (s:=s) (t:=t) E D disj (δ⁻¹ • y.1,y.2)
  have hx₁ : vecMul x H₀=δ⁻¹ • y.1 := congrArg Prod.fst hx
  have hx₂ : vecMul x F=y.2 := congrArg Prod.snd hx
  refine ⟨x,Prod.ext ?_ hx₂⟩
  change vecMul x H=y.1
  rw [hscale,Matrix.vecMul_smul,hx₁,smul_smul,mul_inv_cancel₀ hδ,one_smul]

/-- Exact frozen-chart upgrade of reserved successor routing. The
raw successor head may be reordered independently at each local
witness; nevertheless the original chart E and exact unscaled donor
seed are used in every seat polynomial. -/
theorem nested_axes_frozen_reserved_successor
    {J O I : Type*} [Fintype J] [Finite I]
    (E : Fin s ⊕ Fin (b-s) ≃ Fin b) (D : Fin t ⊕ Fin (b-t) ≃ Fin b)
    (disj : ∀ i j,outPart E i≠outPart D j)
    (raw : I ↪ Fin s) (seed : Matrix (Fin m) (Fin (b-s)) ℂ)
    (coeff : Matrix (Fin m) (Fin (b-s)) ℂ→J→Fin m→ℂ)
    (hc : LinearIndependent ℂ (coeff seed))
    (slots : J ⊕ (O ⊕ I) ≃ Fin (b-t)) :
    ∃ (U : Matrix (Fin s) (Fin b) ℂ) (Y : Matrix (Fin m) (Fin b) ℂ)
      (ordinary : O→Fin b→ℂ),
      let H := literalHeadQuotient (b:=b) (s:=s) E U
      let F := literalHeadQuotient (b:=b) (s:=t) D (coordHead (b:=b) (s:=t) D)
      (pivotBlock E U).det≠0 ∧
      Y*H=seed ∧
      (∀ j,vecMul (vecMul (coeff (Y*H) j) Y) F=axis (slots (.inl j))) ∧
      (∀ j,vecMul (ordinary j) F=axis (slots (.inr (.inl j)))) ∧
      (∀ j,vecMul (U (raw j)) F=axis (slots (.inr (.inr j)))) := by
  let seat : I ↪ Fin (b-t) := ⟨fun i => slots (.inr (.inr i)),
    fun _ _ h => Sum.inr.inj (Sum.inr.inj (slots.injective h))⟩
  obtain ⟨E',he,hRes⟩ := place_successor_literal_chart E D disj raw seat
  let U := coordHead (b:=b) (s:=s) E'
  let H := literalHeadQuotient (b:=b) (s:=s) E U
  let F := literalHeadQuotient (b:=b) (s:=t) D (coordHead (b:=b) (s:=t) D)
  have ⟨hδ,_⟩ := frozen_literal_projection_scale E E' he
  obtain ⟨Y,O,hY,hJ,hO⟩ := one_donor_projected_axes H F
    (frozen_literal_pair_onto E E' D he disj) seed coeff hc slots
  exact ⟨U,Y,O ∘ Sum.inl,hδ,hY,hJ,fun j => hO (.inl j),hRes⟩

#print axioms frozen_literal_projection_scale
#print axioms frozen_literal_pair_onto
#print axioms nested_axes_frozen_reserved_successor
end
end RectangularH3.SmallWide.Split171
