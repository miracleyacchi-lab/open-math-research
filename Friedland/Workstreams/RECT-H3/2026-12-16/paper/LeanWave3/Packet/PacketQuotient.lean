import PacketSpark

/-!
# Exact quotients and one complete reverse cyclic donor step

No quotient is supplied as an unexplained auxiliary subspace. It is
constructed from the already placed successor. Rank tests may depend on
YF in any way, provided the per-slot coefficient lists are independent
on its full-spark locus. Distinct slots need not use disjoint coordinates.
-/
namespace RectangularH3.Packet

open Matrix

noncomputable section

variable {b m k s : ℕ}

/-- Full column quotient together with a splitting of the raw middle space. -/
structure QuotientSplit (U : Matrix (Fin s) (Fin b) ℂ)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ) : Prop where
  killed : U * F = 0
  lifted : ∃ L : Matrix (Fin (b-s)) (Fin b) ℂ, L * F = 1
  split : ∃ T : Matrix (Fin b) (Fin s) ℂ, ∃ L : Matrix (Fin (b-s)) (Fin b) ℂ,
    T * U + F * L = 1

theorem quotient_split (U : Matrix (Fin s) (Fin b) ℂ)
    (hu : Function.Surjective U.mulVec) :
    ∃ F : Matrix (Fin b) (Fin (b-s)) ℂ, QuotientSplit U F := by
  let A := U.toLin'
  have hs : Function.Surjective A := hu
  have ha : LinearMap.range A = ⊤ := LinearMap.range_eq_top.mpr hs
  have he := LinearMap.finrank_range_add_finrank_ker A
  rw [ha,finrank_top,Module.finrank_pi,Module.finrank_pi,
    Fintype.card_fin,Fintype.card_fin] at he
  let K := LinearMap.ker A
  have hd : Module.finrank ℂ K = b - s := by unfold K; omega
  let e := (Module.finBasisOfFinrankEq ℂ K hd).equivFun
  obtain ⟨T,hT⟩ := LinearMap.exists_rightInverse_of_surjective A ha
  let D := LinearMap.id - T.comp A
  have hD (v : Fin b → ℂ) : D v ∈ K := by
    change A (v - T (A v)) = 0
    rw [map_sub,show A (T (A v)) = A v from LinearMap.congr_fun hT (A v),sub_self]
  let F := K.subtype.comp e.symm.toLinearMap
  let L := e.toLinearMap.comp (D.codRestrict K hD)
  have hF (v : Fin (b-s) → ℂ) : A (F v) = 0 := (e.symm v).property
  have hL (v : Fin (b-s) → ℂ) : L (F v) = v := by
    have hv : D.codRestrict K hD (F v) = e.symm v := by
      apply Subtype.ext
      change F v - T (A (F v)) = F v
      rw [hF,map_zero,sub_zero]
    change e (D.codRestrict K hD (F v)) = v
    rw [hv,e.apply_symm_apply]
  have hFL (v : Fin b → ℂ) : F (L v) = D v := by
    change K.subtype (e.symm (e (D.codRestrict K hD v))) = D v
    rw [e.symm_apply_apply]
    rfl
  refine ⟨LinearMap.toMatrix' F,?_,⟨LinearMap.toMatrix' L,?_⟩,
    ⟨LinearMap.toMatrix' T,LinearMap.toMatrix' L,?_⟩⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',map_zero]
    exact LinearMap.ext hF
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
    exact LinearMap.ext hL
  · apply Matrix.toLin'.injective
    rw [map_add,Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix',
      Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
    refine LinearMap.ext fun v => ?_
    change T (A v) + F (L v) = v
    rw [hFL]
    exact add_sub_cancel _ _

/-- A killed row is precisely an actual linear combination of successor rows. -/
theorem QuotientSplit.exact {U : Matrix (Fin s) (Fin b) ℂ}
    {F : Matrix (Fin b) (Fin (b-s)) ℂ} (h : QuotientSplit U F) (v : Fin b → ℂ) :
    vecMul v F = 0 ↔ ∃ w : Fin s → ℂ, vecMul w U = v := by
  constructor
  · intro hv
    obtain ⟨T,L,he⟩ := h.split
    refine ⟨vecMul v T,?_⟩
    have hh := congrArg (vecMul v) he
    rw [vecMul_add,← vecMul_vecMul,← vecMul_vecMul,hv,zero_vecMul,add_zero,vecMul_one] at hh
    exact hh
  rintro ⟨w,rfl⟩
  rw [vecMul_vecMul,h.killed,vecMul_zero]

/-- This step starts with the successor U, not with an assumed kernel
or any preselected middle matrix Y₀. The chosen actual Y satisfies every
per-slot test simultaneously, preserves the raw rank, and is eligible
to serve as successor whenever m ≥ k. -/
theorem active_step {ι : Type*} [Fintype ι] {p n : ι → ℕ}
    (B : ∀ i, Matrix (Fin (p i)) (Fin k) ℂ)
    (A : Matrix (Fin m) (Fin (b-s)) ℂ → ∀ i, Matrix (Fin (n i)) (Fin m) ℂ)
    (hb : ∀ i, Function.Surjective (B i).mulVec)
    (ha : ∀ Z, Spark Z → ∀ i, Function.Surjective (A Z i).mulVec)
    (hw : ∀ i, p i + n i ≤ k) (hm : m ≤ b)
    (U : Matrix (Fin s) (Fin b) ℂ) (Q : Matrix (Fin b) (Fin k) ℂ)
    (hu : Function.Surjective U.mulVec) (hq : farRank (U * Q)) (hs : k ≤ s) :
    ∃ F : Matrix (Fin b) (Fin (b-s)) ℂ, ∃ Y : Matrix (Fin m) (Fin b) ℂ,
       QuotientSplit U F ∧ Spark (Y * F) ∧ Function.Surjective Y.mulVec ∧
       farRank (Y * Q) ∧ ∀ i,
         Function.Surjective (stackRows (B i) (A (Y * F) i * (Y * Q))).mulVec := by
  obtain ⟨F,hf⟩ := quotient_split U hu
  obtain ⟨Y₀,h₀,hz⟩ := fresh_spark F hm hf.lifted
  obtain ⟨Y,he,hr,hs',hw'⟩ := strong_conditioned_slots B (A (Y₀ * F)) hb (ha _ hz) hw
    Y₀ h₀ U F Q hf.killed (hq hs)
  exact ⟨F,Y,hf,he.symm ▸ hz,hr,hs',fun i => by rw [he]; exact hw' i⟩

end

#print axioms quotient_split
#print axioms QuotientSplit.exact
#print axioms active_step

end RectangularH3.Packet
