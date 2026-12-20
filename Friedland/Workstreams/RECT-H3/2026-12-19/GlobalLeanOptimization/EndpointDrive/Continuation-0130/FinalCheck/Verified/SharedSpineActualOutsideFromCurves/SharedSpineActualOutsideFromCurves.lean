import SharedSpineActualContactMovementNormalCurve
import SharedSpineActualStationaryNormalCurve
import SharedSpineActualSupportJetAllVel
import SharedSpineActualOutsideSameM

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap Polynomial
open scoped TensorProduct

/-- The single remaining local regularity certificate is attached to
the literal support restrictions of actual raw kernel curves through
the selected point, in the fixed chart bases. -/
def actual_support_restrictions_regular_along_curves
    {a b c r : ℕ} {I : Fin r → Type*}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (pa : Fin r → Fin a) (pb : Fin r → Fin b)
    (bU : ∀ i, Basis (I i) ℂ (rawPairZeroChart (pa i) (pb i)))
    (N₀ : RawIndex a b c → ℂ) (w₀ : ℕ) : Prop :=
  ∀ (ρ : ∀ i, rawPairZeroChart (pa i) (pb i)) (w : Fin r → Fin c → ℂ)
    (N : RawIndex a b c → ℂ[X]),
    actual_all_mark_normal_pencil x y z (fun i => (ρ i).val) w *ᵥ N = 0 →
    (∀ j, (N j).eval 0 = N₀ j) →
    ∀ i : Fin r,
      let A := original_support_restrict_rows N (x i) (y i) (ρ i).val (fun j => (bU i j).val)
      ∃ (n q : Type) (_ : Fintype q) (er : Fin w₀ ⊕ n ≃ I i) (ec : Fin w₀ ⊕ q ≃ Fin c)
        (B : Matrix (Fin w₀) (Fin w₀) ℂ[X]) (C : Matrix (Fin w₀) q ℂ[X])
        (D : Matrix n (Fin w₀) ℂ[X]) (E : Matrix n q ℂ[X]) (S : Set ℂ),
        A.submatrix er ec = Matrix.fromBlocks B C D E ∧
        S.Infinite ∧ (∀ t ∈ S, (A.map (Polynomial.evalRingHom t)).rank ≤ w₀) ∧
        (B.map (Polynomial.evalRingHom 0)).det ≠ 0

/-- Both original motions now feed the outside tests of the same M.
No separate abstract common radical or prescribed test-jet assumption
is exposed; only same-point physical restriction regularity remains. -/
theorem actual_outside_mem_same_M_from_physical_curves
    {a b c r : ℕ} {k n q : Type*} [Fintype k] [DecidableEq k] [Fintype q]
    {I : Fin r → Type}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (pa : Fin r → Fin a) (pb : Fin r → Fin b)
    (hx : ∀ i, x i (pa i) ≠ 0) (hy : ∀ i, y i (pb i) ≠ 0)
    (N₀ : RawIndex a b c → ℂ)
    (er : k ⊕ n ≃ RawArm a b c r) (ec : k ⊕ q ≃ RawIndex a b c)
    (hPivot : ((originalNormalMatrix x y z).submatrix
      (fun i => er (.inl i)) (fun j => ec (.inl j))).det ≠ 0)
    (hN₀ : originalNormalMatrix x y z *ᵥ N₀ = 0)
    (hMax : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ),
      (originalNormalMatrix x' y' z').rank ≤ Fintype.card k)
    (T : Dual ℂ ((Fin c → ℂ) ⊗[ℂ] (Pair a b ⧸ radialSpan x y)))
    (hT : ∀ e v, (TensorProduct.curry T) e ((radialSpan x y).mkQ v) = rawNormal N₀ e v)
    (bU : ∀ i, Basis (I i) ℂ (rawPairZeroChart (pa i) (pb i))) (w₀ : ℕ)
    (hReg : actual_support_restrictions_regular_along_curves x y z pa pb bU N₀ w₀) :
    let R := radialSpan x y
    let P := LinearMap.range (TensorProduct.curry T)
    let S := P.dualCoannihilator
    let U (i : Fin r) := rawPairZeroChart (pa i) (pb i)
    let D (i : Fin r) := (R.mkQ.comp (pairDLinear (x i) (y i))).comp (U i).subtype
    ∀ (J : Fin r → Submodule ℂ S)
      (_hJ : ∀ i, (J i).map S.subtype = (actualRawJ (x i) (y i) (z i) (rawNormal N₀) (U i)).map (D i)),
      ∀ (i : Fin r) (p : P) (v : S),
        p ∈ actual_singular_support_at x y T i (U i) → v ∈ J i →
        p ⊗ₜ[ℂ] v ∈ LinearMap.range (selectedTerm (fun i => (TensorProduct.curry T).rangeRestrict (z i)) J) := by
  classical
  let R := radialSpan x y
  let P := LinearMap.range (TensorProduct.curry T)
  let S := P.dualCoannihilator
  let U (i : Fin r) := rawPairZeroChart (pa i) (pb i)
  let D (i : Fin r) := (R.mkQ.comp (pairDLinear (x i) (y i))).comp (U i).subtype
  let F := (TensorProduct.curry T).rangeRestrict
  dsimp only
  intro J hJ
  have hExtend (ρ : ∀ i, U i) (w : Fin r → Fin c → ℂ) (N : RawIndex a b c → ℂ[X])
      (hN : actual_all_mark_normal_pencil x y z (fun i => (ρ i).val) w *ᵥ N = 0)
      (hN0 : ∀ j, (N j).eval 0 = N₀ j)
      (i : Fin r) (p : P) (hp : p ∈ actual_singular_support_at x y T i (U i)) :
      ∃ u₀ u₁ : Fin c → ℂ, F u₀ = p ∧ ∀ τ : U i,
        (formJet (p.val.comp R.mkQ)
          (rawNormal (fun j => (N j).coeff 1) u₀ + rawNormal N₀ u₁)
          (pairDerivativeJet (x i) (y i) (ρ i).val τ.val)).snd = 0 := by
    obtain ⟨u₀,hu₀⟩ := p.property
    have hu₀' : F u₀ = p := Subtype.ext hu₀
    have hCoeff0 : (fun j => (N j).coeff 0) = N₀ :=
      funext fun j => (Polynomial.coeff_zero_eq_eval_zero _).trans (hN0 j)
    have hS0 : rawNormal N₀ u₀ = p.val.comp R.mkQ := by
      apply LinearMap.ext
      intro v
      change rawNormal N₀ u₀ v = p.val (R.mkQ v)
      rw [← hT, hu₀]
    have hp' : rawNormal (fun j => (N j).coeff 0) u₀ ∈
        actual_raw_singular_support (rawNormal (fun j => (N j).coeff 0)) (x i) (y i) (U i) := by
      rw [hCoeff0]
      refine ⟨⟨u₀,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
      apply LinearMap.ext
      intro v
      have hh := DFunLike.congr_fun (LinearMap.mem_ker.mp hp) v
      change p.val (R.mkQ (pairD (x i) v.val.1 (y i) v.val.2)) = 0 at hh
      change rawNormal N₀ u₀ (pairD (x i) v.val.1 (y i) v.val.2) = 0
      rw [hS0]
      exact hh
    obtain ⟨ni,qi,hqi,eri,eci,B,C,D',E,S',hb,hs,hr,hb0⟩ := hReg ρ w N hN hN0 i
    have hr' : ∀ t ∈ S', ((original_support_restrict_rows N (x i) (y i) (ρ i).val
        (fun j => (bU i j).val)).map (Polynomial.evalRingHom t)).rank ≤ Fintype.card (Fin w₀) := by
      simpa only [Fintype.card_fin] using hr
    obtain ⟨u₁,hu₁⟩ := original_support_jet_all_velocity_tests N (x i) (y i) (ρ i).val (U i)
      (bU i) eri eci B C D' E S' hs hb hr' hb0 u₀ hp'
    refine ⟨u₀,u₁,hu₀',?_⟩
    intro τ
    simpa only [hCoeff0,hS0] using hu₁ τ
  apply actual_outside_contact_mem_same_M x y z N₀ T hT U J hJ
  · intro i p hp ρ hρ η hη
    let ρ' : ∀ i, U i := Pi.single i ρ
    have heq : ρ' i = ρ := Pi.single_eq_same _ _
    have hρ' (j : Fin r) : ρ' j ∈ actualRawJ (x j) (y j) (z j) (rawNormal N₀) (U j) := by
      by_cases hj : j = i
      · subst j
        rwa [heq]
      · rw [show ρ' j = 0 from Pi.single_eq_of_ne hj _]
        exact Submodule.zero_mem _
    obtain ⟨w,N,hN,hN0,hN1⟩ := actual_radical_velocities_stationary_normal_curve x y z pa pb hx hy
      N₀ er ec hPivot hN₀ hMax ρ' hρ'
    obtain ⟨u₀,u₁,-,hJet⟩ := hExtend ρ' w N hN hN0 i p hp
    have hd := hJet η
    have hv := DFunLike.congr_fun (LinearMap.mem_ker.mp hη) u₁
    change rawNormal N₀ u₁ (pairD (x i) η.val.1 (y i) η.val.2) = 0 at hv
    have hZero : rawNormal (fun j => (N j).coeff 1) = 0 := by
      rw [funext hN1]
      simp [rawNormal]
    simp only [hZero,LinearMap.zero_apply,zero_add,heq,formJet_pairDerivative_snd,hv,add_zero] at hd
    have hsym : pairD ρ.val.1 η.val.1 ρ.val.2 η.val.2 =
        pairD η.val.1 ρ.val.1 η.val.2 ρ.val.2 := by
      funext s t
      simp only [pairD]
      ring
    rw [← hsym]
    exact hd
  · intro Q hQr hQ i p hp
    have hQ' (i : Fin r) (ρ : U i)
        (hρ : ρ ∈ actualRawJ (x i) (y i) (z i) (rawNormal N₀) (U i)) :
        Q (F (z i)) (pairD (x i) ρ.val.1 (y i) ρ.val.2) = 0 := by
      have h := Submodule.mem_map_of_mem (f := D i) hρ
      rw [← hJ i] at h
      obtain ⟨v,hv,heq⟩ := h
      exact hQ i ⟨v,hv⟩ _ heq.symm
    obtain ⟨ρ,w,N,hρ,hN,hN0,hN1⟩ := actual_contact_movement_normal_curve x y z pa pb hx hy
      N₀ er ec hPivot hN₀ hMax T hT Q hQr hQ'
    obtain ⟨u₀,u₁,hu₀,hJet⟩ := hExtend ρ w N hN hN0 i p hp
    refine ⟨ρ i,u₁,hρ i,?_⟩
    intro τ
    have hj := hJet τ
    rw [hN1,LinearMap.comp_apply,hu₀] at hj
    exact hj

#print axioms actual_outside_mem_same_M_from_physical_curves
end RectangularH3.SharedSpine.Literal
