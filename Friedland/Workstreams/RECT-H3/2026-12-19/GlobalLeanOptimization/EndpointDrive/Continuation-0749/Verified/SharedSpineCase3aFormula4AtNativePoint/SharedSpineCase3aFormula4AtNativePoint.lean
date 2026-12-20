import SharedSpineCase3aOutsideSpanOnContactPoint
import SharedSpineActualStaticSupportRankReadback
import SharedSpineSameContactCharge
import SharedSpineActualMatrixCoordinatePivot

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

set_option maxHeartbeats 1700000 in
/-- Final charge inequality in the original Case 3a quotient. In particular
the kept columns and the outside singular support are compared in the
same image of the actual normal, before taking the quotient by C₀. -/
theorem actual_case3a_formula4_at_native_point
    {a b c r μ w m E p H ν σ k s j f : ℕ} {n q I : Type}
    [Fintype q] [Fintype I]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (pa : Fin r → Fin a) (pb : Fin r → Fin b)
    (hx : ∀ i, x i (pa i) ≠ 0) (hy : ∀ i, y i (pb i) ≠ 0)
    (N : RawIndex a b c → ℂ)
    (er : Fin μ ⊕ n ≃ RawArm a b c r) (ec : Fin μ ⊕ q ≃ RawIndex a b c)
    (hPivot : ((originalNormalMatrix x y z).submatrix
      (fun i => er (.inl i)) (fun j => ec (.inl j))).det ≠ 0)
    (hN : originalNormalMatrix x y z *ᵥ N = 0)
    (hMax : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ),
      (originalNormalMatrix x' y' z').rank ≤ μ)
    (hMaxNormal : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ)
      (z' : Fin r → Fin c → ℂ) (N' : RawIndex a b c → ℂ),
      (originalNormalMatrix x' y' z').rank = μ → originalNormalMatrix x' y' z' *ᵥ N' = 0 →
      finrank ℂ (LinearMap.range (rawNormal N')) ≤ p)
    (hp : finrank ℂ (LinearMap.range (rawNormal N)) = p) (hpC : p < c)
    (keep : Fin w ↪ Fin r) (ow : {i : Fin r // i ∉ Set.range keep})
    (bU : ∀ i, Basis I ℂ (rawPairZeroChart (pa i) (pb i)))
    (localRows : ∀ i : {i : Fin r // i ∉ Set.range keep}, Fin w → rawPairZeroChart (pa i.val) (pb i.val))
    (hOut : ∀ i : {i : Fin r // i ∉ Set.range keep},
      Matrix.det (Matrix.of (fun t l : Fin w =>
        rawNormal N (z (keep l)) (pairD (x i.val) (localRows i t).val.1
          (y i.val) (localRows i t).val.2))) ≠ 0)
    (hW : ∀ i, (actual_static_support_restriction N (x i) (y i) (fun t => (bU i t).val)).rank = w)
    (hMaxW : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ)
      (N' : RawIndex a b c → ℂ), (∀ i, x' i (pa i) ≠ 0) → (∀ i, y' i (pb i) ≠ 0) →
      (originalNormalMatrix x' y' z').rank = μ → originalNormalMatrix x' y' z' *ᵥ N' = 0 →
      finrank ℂ (LinearMap.range (rawNormal N')) = p →
      ∀ i, (actual_static_support_restriction N' (x' i) (y' i) (fun t => (bU i t).val)).rank ≤ w)
    (hL0 : 0 < (a-1)+(b-1)) (hLc : (a-1)+(b-1) < c)
    (hf : 0 < f) (hfL : f ≤ (a-1)+(b-1)) (hw : 0 < w)
    (hν0 : 0 < ν) (hDepth : m+j+w = (a-1)+(b-1))
    (hBudget : E = (a-1)+(b-1)+f) (hpw : p = w+s)
    (hSchubert : k*(m+j)*s ≤ p*H) :
    let R := radialSpan x y
    let U i := rawPairZeroChart (pa i) (pb i)
    let D i := ((R.mkQ.comp (pairDLinear (x i) (y i))).comp (U i).subtype)
    let V i := LinearMap.range (D i)
    ∀ (_hV : ∀ i, finrank ℂ (V i) = (a-1)+(b-1))
      (_hRad : ∀ i, finrank ℂ ((actualRawJ (x i) (y i) (z i) (rawNormal N) (U i)).map (D i)) = m)
      (_hE : finrank ℂ (Pair a b ⧸ R) = E) (_hEH : E=p+H)
      (_hν : ν + finrank ℂ (LinearMap.range (projectedMovingArm z (fun i => (V i).subtype))) = c*E)
      (_hσ : r*((a-1)+(b-1))=c*E+σ),
      let L : ℚ := ((a-1)+(b-1) : ℕ)
      (k:ℚ)*(f/L) < (1+f/L)*(1/(1-L/c)+f/L) := by
  classical
  dsimp only
  intro hV hRad hE hEH hν hσ
  let R := radialSpan x y
  let U i := rawPairZeroChart (pa i) (pb i)
  let D i := ((R.mkQ.comp (pairDLinear (x i) (y i))).comp (U i).subtype)
  obtain ⟨T,hT,J,hJ,hInd,hSpan,hCharge⟩ := actual_case3a_outside_span_and_contact_charge
    x y z pa pb hx hy N er ec hPivot hN hMax hMaxNormal hp hpC keep ow.val
    (fun t => (localRows ow t).val) (hOut ow) hV hRad hE hEH hν hσ
  let F := (TensorProduct.curry T).rangeRestrict
  let P := LinearMap.range (TensorProduct.curry T)
  let S := P.dualCoannihilator
  let M := LinearMap.range (selectedTerm (fun i => F (z i)) J)
  let K := fun t => F (z (keep t))
  let C₀ := Submodule.span ℂ (Set.range K)
  let Pout (i : {i : Fin r // i ∉ Set.range keep}) : Submodule ℂ P := actual_singular_support_at x y T i.val (U i.val)
  have hpT : finrank ℂ P = p := by
    obtain ⟨T',hT',-,hRank'⟩ := actual_raw_normal_tensor_quotient x y z N hN
    have hSame : TensorProduct.curry T = TensorProduct.curry T' := by
      apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro v
      obtain ⟨b,rfl⟩ := R.mkQ_surjective v
      exact (hT u b).trans (hT' u b).symm
    change finrank ℂ (LinearMap.range (TensorProduct.curry T)) = p
    rw [hSame,hRank',hp]
  have hdS : finrank ℂ S = H := by
    have hd := Subspace.finrank_add_finrank_dualCoannihilator_eq P
    change finrank ℂ P + finrank ℂ S = finrank ℂ (Pair a b ⧸ R) at hd
    rw [hpT,hE] at hd
    omega
  have hdC : finrank ℂ (P ⧸ C₀) = s := by
    have hd := Submodule.finrank_quotient_add_finrank C₀
    change finrank ℂ (P ⧸ C₀) + finrank ℂ C₀ = finrank ℂ P at hd
    have hC : finrank ℂ C₀ = w := by
      change finrank ℂ (Submodule.span ℂ (Set.range K)) = w
      rw [finrank_span_eq_card hInd,Fintype.card_fin]
    rw [hC,hpT] at hd
    omega
  have hOnto (i : {i : Fin r // i ∉ Set.range keep}) (u : P ⧸ C₀) :
      ∃ p' ∈ Pout i, C₀.mkQ p' = u := by
    let A := (D i.val).dualMap.comp P.subtype
    let B : Matrix (Fin w) (Fin w) ℂ := Matrix.of (fun t l =>
      rawNormal N (z (keep l)) (pairD (x i.val) (localRows i t).val.1
        (y i.val) (localRows i t).val.2))
    have hRead : A.comp F =
        (((pairDLinear (x i.val) (y i.val)).comp (U i.val).subtype).dualMap.comp (rawNormal N)) := by
      apply LinearMap.ext
      intro v
      apply LinearMap.ext
      intro t
      exact hT v (pairD (x i.val) t.val.1 (y i.val) t.val.2)
    have hRank : finrank ℂ (LinearMap.range A) ≤ w := by
      have he : LinearMap.range (A.comp F) = LinearMap.range A := by
        rw [LinearMap.range_comp]
        change (LinearMap.range (TensorProduct.curry T).rangeRestrict).map A = _
        rw [(TensorProduct.curry T).range_rangeRestrict,Submodule.map_top]
      rw [← he,hRead,← actual_static_support_restriction_rank_eq N (x i.val) (y i.val)
        (U i.val) (bU i.val)]
      exact (hW i.val).le
    have hInd' : LinearIndependent ℂ (A ∘ K) := by
      rw [Fintype.linearIndependent_iff]
      intro d hd
      have hb : B *ᵥ d = 0 := by
        funext t
        let ev : Dual ℂ (U i.val) →ₗ[ℂ] ℂ :=
          { toFun := fun g => g (localRows i t)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have he := congrArg ev hd
        simp only [map_sum,map_smul,smul_eq_mul,map_zero] at he
        have hh (l : Fin w) : ev ((A ∘ K) l) = B t l :=
          hT _ _
        simp_rw [hh] at he
        change (∑ l, B t l * d l) = 0
        simpa only [mul_comm] using he
      have hUnit : IsUnit B := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hOut i))
      have hZero := Matrix.mulVec_injective_iff_isUnit.mpr hUnit (hb.trans (Matrix.mulVec_zero B).symm)
      intro t
      exact congrFun hZero t
    have hle : Submodule.span ℂ (Set.range (A ∘ K)) ≤ LinearMap.range A :=
      Submodule.span_le.mpr (by rintro _ ⟨t,rfl⟩; exact ⟨K t,rfl⟩)
    have hEq : C₀.map A = LinearMap.range A := by
      change (Submodule.span ℂ (Set.range K)).map A = _
      rw [Submodule.map_span,← Set.range_comp]
      apply Submodule.eq_of_le_of_finrank_le hle
      rw [finrank_span_eq_card hInd',Fintype.card_fin]
      exact hRank
    obtain ⟨v,hv⟩ := C₀.mkQ_surjective u
    obtain ⟨v',hv',he⟩ := (hEq.symm ▸ LinearMap.mem_range_self A v : A v ∈ C₀.map A)
    refine ⟨v-v',?_ ,?_⟩
    · change A (v-v') = 0
      rw [map_sub,he,sub_self]
    · have hv0 : C₀.mkQ v' = 0 := (Submodule.Quotient.mk_eq_zero _).2 hv'
      rw [map_sub,hv0,sub_zero,hv]
  have hMax' : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ)
      (z' : Fin r → Fin c → ℂ), (originalNormalMatrix x' y' z').rank ≤ Fintype.card (Fin μ) := by
    simpa only [Fintype.card_fin] using hMax
  have hMaxNormal' : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ)
      (N' : RawIndex a b c → ℂ), (originalNormalMatrix x' y' z').rank = Fintype.card (Fin μ) →
      originalNormalMatrix x' y' z' *ᵥ N' = 0 →
      finrank ℂ (LinearMap.range (rawNormal N')) ≤ finrank ℂ (LinearMap.range (rawNormal N)) := by
    simpa only [Fintype.card_fin,hp] using hMaxNormal
  have hReg := actual_support_curves_regular_of_joint_raw_maxima
    x y z pa pb hx hy N bU w er ec hPivot hMax' hMaxNormal'
    (fun x' y' z' N' hX hY hr hn hP => hMaxW x' y' z' N' hX hY
      (by simpa only [Fintype.card_fin] using hr) hn (hP.trans hp))
    (fun i => actual_matrix_rank_coordinate_pivot _ w (hW i))
  have hOutM := actual_outside_mem_same_M_from_physical_curves x y z pa pb hx hy N er ec hPivot hN
    hMax' T hT bU w hReg J hJ
  have hIn (t : Fin w) (v : J (keep t)) : K t ⊗ₜ[ℂ] (v : S) ∈ M := by
    let e : ∀ i, J i := Pi.single (keep t) v
    refine ⟨e,?_⟩
    rw [selectedTerm_apply,Finset.sum_eq_single (keep t)]
    · simp only [e,Pi.single_eq_same,K]
    · intro b _ hb
      simp only [e,Pi.single_eq_of_ne hb,Submodule.coe_zero,TensorProduct.tmul_zero]
    · simp
  have hJdim (i) : finrank ℂ (J i) = m := by
    rw [← Submodule.finrank_map_subtype_eq S (J i), hJ i]
    exact hRad i
  have hm : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    rw [this,mul_zero] at hCharge
    omega
  let L : ℚ := ((a-1)+(b-1) : ℕ)
  have hrel : (m:ℚ)+(j:ℚ) = L-(w:ℚ) := by
    have hh : (m:ℚ)+(j:ℚ)+(w:ℚ) = L := by dsimp only [L]; exact_mod_cast hDepth
    linarith
  have hpq : (p:ℚ) = L+(f:ℚ)-(H:ℚ) := by
    have h₁ : (E:ℚ) = L+(f:ℚ) := by dsimp only [L]; exact_mod_cast hBudget
    have h₂ : (E:ℚ) = (p:ℚ)+(H:ℚ) := by exact_mod_cast hEH
    linarith
  have hs' : (r:ℚ)*L = (c:ℚ)*(L+f)+(σ:ℚ) := by
    have h : (r:ℚ)*L = (c:ℚ)*(E:ℚ)+(σ:ℚ) := by dsimp only [L]; exact_mod_cast hσ
    have he : (E:ℚ) = L+(f:ℚ) := by dsimp only [L]; exact_mod_cast hBudget
    rwa [he] at h
  have hcp : (c-p : ℚ) = ((c-p : ℕ) : ℚ) := by
    rw [Nat.cast_sub hpC.le]
  have hCharge' : (r:ℚ)*(m:ℚ) = (ν:ℚ)+(σ:ℚ)+(c-p)*(H:ℚ)+(finrank ℂ M:ℚ) := by
    rw [hcp]
    exact_mod_cast hCharge
  exact formula4_from_same_contact_flag K (fun t => J (keep t)) hInd (fun t => hJdim (keep t))
    C₀ (fun t => Submodule.subset_span (Set.mem_range_self t)) M hIn Pout
    (fun i => J i.val) hSpan hOnto (fun i {p'} {v'} hp' hv' => hOutM i.val p' v' hp' hv')
    hdC hdS L c f r p j ν σ k (by dsimp only [L]; exact_mod_cast hL0) (by dsimp only [L]; exact_mod_cast hLc)
    (by exact_mod_cast hf) (by dsimp only [L]; exact_mod_cast hfL) hw hm (by positivity)
    (by rw [← hJdim ow.val,← hdS]; exact Submodule.finrank_le _)
    (by positivity) (by exact_mod_cast hν0) (by positivity) hrel hpq (by exact_mod_cast hpw)
    hs' hCharge' (by exact_mod_cast hSchubert)

#print axioms actual_case3a_formula4_at_native_point
end RectangularH3.SharedSpine.Literal
