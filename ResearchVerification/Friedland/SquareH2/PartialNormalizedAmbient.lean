import ResearchVerification.Friedland.SquareH2.NormalizedAmbientMinrank
import ResearchVerification.Friedland.SquareGroupedArithmetic

/-! Partial own-mark normalization. Use the existing checked
full-basis normalization, but lift the ambient polynomial only from
the ACTUAL k marked radial pairs plus E external pairs. The other
m-k basis columns are auxiliary invertible-coordinate choices:
no radial equation is imposed there. Hence the exact budget is k+E,
not m+E and not E alone.

This eliminates the need for a separate shared-factor exceptional
stratum in grouped square pair blocks whenever the original total
point count is at least 3m and at most m points are withheld. -/

namespace ResearchVerification.Friedland.SquareH2.PartialNormalizedAmbient

open Matrix MvPolynomial NormalizedAmbientMinrank
open scoped Nat BigOperators

variable {m E k : ℕ}

def extend (e : Fin k ↪ Fin m) :
    (Fin k ⊕ Fin E) × (Fin m ⊕ Fin m) → Full m E :=
  fun p => (Sum.map e id p.1,p.2)

theorem extend_injective (e : Fin k ↪ Fin m) :
    Function.Injective (extend (E:=E) e) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  apply Prod.ext
  · change Sum.map e id i=Sum.map e id j at h1
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact congrArg Sum.inl (e.injective (Sum.inl.inj h1))
      | inr j => cases h1
    | inr i =>
      cases j with
      | inl j => cases h1
      | inr j => exact congrArg Sum.inr (Sum.inr.inj h1)
  · exact h2

theorem normalized_open (e : Fin k ↪ Fin m)
    (H : ℕ) (hH : 0 < H) (hm : H ≤ m)
    (hbudget : H*(2*m-H) ≤ k+E) :
    ∃ Q : MvPolynomial (External m E) ℂ,Q ≠ 0 ∧
      ∀ v : External m E → ℂ,eval v Q ≠ 0 →
        ∀ M : Mat m,M.rank ≤ H → (∀ i : Fin k,M (e i) (e i)=0) →
          (∀ r,(∑ i,∑ j,M i j*v (r,.inl i)*v (r,.inr j))=0) → M=0 := by
  classical
  obtain ⟨P₀,hP₀,hgood⟩ := AmbientMinrank.radial_minrank_open
    (J:=Fin m) (C:=Fin m) (R:=Fin k ⊕ Fin E) H hH
    (by simpa only [Fintype.card_fin] using hm)
    (by simpa only [Fintype.card_fin] using hm)
    (by simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using hbudget)
  let f := extend (E:=E) e
  let P : MvPolynomial (Full m E) ℂ := rename f P₀
  have hP : P ≠ 0 := by
    intro hz
    apply hP₀
    apply rename_injective f (extend_injective e)
    simpa only [P,map_zero] using hz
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
  have hv₀ : eval (join Y Z v ∘ f) P₀ ≠ 0 := by
    simpa only [P,eval_rename] using hv
  have hradA (r : Fin k ⊕ Fin E) :
      (∑ i,∑ j,A i j*(join Y Z v ∘ f) (r,.inl i)*
        (join Y Z v ∘ f) (r,.inr j))=0 := by
    rw [← bilinear_eq_sum]
    cases r with
    | inl i =>
      change bilinear A (fun j => Y j (e i)) (fun j => Z j (e i))=0
      rw [← basis_image Y (e i),← basis_image Z (e i),
        bilinear_transport A Y Z M hT,bilinear_basis]
      exact hd i
    | inr i =>
      change bilinear A (Y.mulVec (fun j => v (i,.inl j)))
        (Z.mulVec (fun j => v (i,.inr j)))=0
      rw [bilinear_transport A Y Z M hT,bilinear_eq_sum]
      exact hrad i
  have hzero := hgood (join Y Z v ∘ f) hv₀ A hA hradA
  rw [hzero,Matrix.mul_zero,Matrix.zero_mul] at hT
  exact hT.symm

/-- The original critical count is at least 3m for every square
format with a>=8. The only m<9 case is the literal 8-cube. -/
theorem expected_ge_three (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m) :
    3*m ≤ SquareWidthAnchors.expected a m := by
  by_cases h8 : m=8
  · have he : a=8 := by omega
    subst a
    subst m
    decide
  have hm9 : 9 ≤ m := by omega
  have hprod : 3*(a+(2*m-2)) ≤ a*m := by
    obtain ⟨b,hb⟩ : ∃ b : ℕ,a=b+8 := ⟨a-8,by omega⟩
    obtain ⟨d,hd⟩ : ∃ d : ℕ,m=d+9 := ⟨m-9,by omega⟩
    rw [hb,hd]
    rw [show b+8+(2*(d+9)-2)=b+2*d+24 by omega]
    calc
      _ ≤ 3*(b+2*d+24)+(b*d+6*b+2*d) := Nat.le_add_right _ _
      _ = _ := by ring
  have hlow := (SquareGroupedArithmetic.rounding_bounds a m (by omega) hm).2.1
  change a*m*m ≤ (a+(2*m-2))*SquareWidthAnchors.expected a m at hlow
  have H : (a+(2*m-2))*(3*m) ≤ a*m*m := by
    calc
      _ = (3*(a+(2*m-2)))*m := by ring
      _ ≤ _ := Nat.mul_le_mul_right m hprod
  by_contra! hn
  exact (not_lt_of_ge (H.trans hlow))
    (Nat.mul_lt_mul_of_pos_left hn (by omega))

/-- In every admissible grouped pair block, the total count after
withholding B labels is sufficient for ambient rank-one exclusion.
The own k labels may be normalized without being discarded. -/
theorem total_pair_budget (a m B k : ℕ) (ha : 8 ≤ a) (hm : a ≤ m)
    (hB : B ≤ m) (hk : k ≤ m) :
    let r := SquareWidthAnchors.expected a m
    let E := r-B-k
    k+E=r-B ∧ 2*m-1 ≤ k+E := by
  have H := expected_ge_three a m ha hm
  dsimp only
  omega

#print axioms normalized_open
#print axioms expected_ge_three
#print axioms total_pair_budget

end ResearchVerification.Friedland.SquareH2.PartialNormalizedAmbient
