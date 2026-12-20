# 第3版：固定ソースから抽出した型（実装していない）
変数・型クラス・namespace/import はリンク先を正とする。新規ビルドなし。

## ProjectedLift.lean
[固定ソース](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanLowMemory/ProjectedLift.lean) / blob 20d043f4986ba1cb3124bf699c22078b1549c8e7 / SHA256 91ce7f3e4c5f613867079c21b8635bcbde7098ed2ad13c54e0470c2c8baa0bb5

```lean
theorem surjective_of_projected_and_kernel
    (F : M →ₗ[K] N) (π : N →ₗ[K] Q)
    (hp : Function.Surjective (π.comp F))
    (hk : ∀ n ∈ LinearMap.ker π, ∃ m, F m = n) :
    Function.Surjective F
```

```lean
theorem surjective_of_projected_lift
    (F : M →ₗ[K] N) (π : N →ₗ[K] Q)
    (e : P →ₗ[K] N) (u : H →ₗ[K] M) (D : H →ₗ[K] P)
    (hp : Function.Surjective (π.comp F))
    (he : LinearMap.range e = LinearMap.ker π)
    (hu : F.comp u = e.comp D)
    (hD : Function.Surjective D) :
    Function.Surjective F
```

```lean
theorem lower_block_surjective (A : X →ₗ[K] U) (B : X →ₗ[K] V) (D : Y →ₗ[K] V)
    (hA : Function.Surjective A) (hD : Function.Surjective D) :
    Function.Surjective (fun x : X × Y => (A x.1, B x.1 + D x.2))
```

## ProjectedTangent.lean
[固定ソース](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanLowMemory/ProjectedTangent.lean) / blob 37412aa2224ad3837ffa3ad189ffe33a5297fd22 / SHA256 70f36bb079191988b525623567e7957fb9a85395e2a5e5ad06bc842c6072278b

```lean
theorem grid_of_mod_projected_tangent {a b c r p : Nat} [Nontrivial (ZMod p)]
    {Q P H : Type*}
    [AddCommGroup Q] [Module (ZMod p) Q] [AddCommGroup P] [Module (ZMod p) P]
    [AddCommGroup H] [Module (ZMod p) H]
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p) (z : Fin r → Fin c → ZMod p)
    (π : (TensorIndex a b c → ZMod p) →ₗ[ZMod p] Q)
    (e : P →ₗ[ZMod p] (TensorIndex a b c → ZMod p))
    (u : H →ₗ[ZMod p] (ArmIndex a b c r → ZMod p)) (D : H →ₗ[ZMod p] P)
    (hp : Function.Surjective (π.comp (tangentMatrix x y z).mulVecLin))
    (he : LinearMap.range e = LinearMap.ker π)
    (hu : (tangentMatrix x y z).mulVecLin.comp u = e.comp D)
    (hD : Function.Surjective D) :
    GridSpan a b c r
```

## SmallModGrid.lean
[固定ソース](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanLowMemory/SmallModGrid.lean) / blob 56a595e9e37862cb360c3a8d12a3d0069dad7064 / SHA256 e5f362532dbe9f8d22f15bf44bdafbb9c498a5c0695c94f30087ae5ed2b0231b

```lean
theorem grid_of_mod_tangent_of_modulus_le {a b c r p : Nat}
    [NeZero p] [Nontrivial (ZMod p)] (hsize : p ≤ 2 * (a * b * c) + 1)
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p) (z : Fin r → Fin c → ZMod p)
    (h : Function.Surjective (tangentMatrix x y z).mulVec) :
    GridSpan a b c r
```

```lean
theorem grid_of_mod_projected_tangent_of_modulus_le {a b c r p : Nat}
    [NeZero p] [Nontrivial (ZMod p)] (hsize : p ≤ 2 * (a * b * c) + 1)
    {Q P H : Type*}
    [AddCommGroup Q] [Module (ZMod p) Q] [AddCommGroup P] [Module (ZMod p) P]
    [AddCommGroup H] [Module (ZMod p) H]
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p) (z : Fin r → Fin c → ZMod p)
    (π : (TensorIndex a b c → ZMod p) →ₗ[ZMod p] Q)
    (e : P →ₗ[ZMod p] (TensorIndex a b c → ZMod p))
    (u : H →ₗ[ZMod p] (ArmIndex a b c r → ZMod p)) (D : H →ₗ[ZMod p] P)
    (hp : Function.Surjective (π.comp (tangentMatrix x y z).mulVecLin))
    (he : LinearMap.range e = LinearMap.ker π)
    (hu : (tangentMatrix x y z).mulVecLin.comp u = e.comp D)
    (hD : Function.Surjective D) :
    GridSpan a b c r
```

## CenteredCyclicNumeric.lean
[固定ソース](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-18/PaperProofFromH3-ExactChart/Checked/CenteredCyclicNumeric.lean) / blob 6f104345ff999b5c8b80e5f0c349d549974d6b0b / SHA256 a7446767dff0ac9fde3351e30725253e5105a49b3e6645111fbbaef5d3462676

```lean
theorem grid_of_numerical_masks (D : Plan a b r) (ha : 4 ≤ a) (hn : D.next = succ)
    (hc : ∀ g : Fin a, size r g + size r (reverse g ⟨0, by omega⟩) ≤ c)
    (hp : ∀ g, size r (reverse g ⟨1, by omega⟩) ≤ (D.cyclicBanks ha hn hc g).e)
    (hs : ∀ g, size r (reverse g ⟨2, by omega⟩) ≤ (D.cyclicBanks ha hn hc g).e)
    (cap : ∀ g t, t ≤ (D.cyclicBanks ha hn hc g).k + 1 →
      paddedCount (D.cyclicBanks ha hn hc g).e
        ((D.cyclicPairs ha hn hc hp hs g).primaryWeight (D.paint (reverse g ⟨1, by omega⟩))) t +
      paddedCount (D.cyclicBanks ha hn hc g).e
        ((D.cyclicPairs ha hn hc hp hs g).secondaryWeight (D.paint (reverse g ⟨2, by omega⟩)))
        ((D.cyclicBanks ha hn hc g).k+1-t) ≤ (D.cyclicBanks ha hn hc g).e)
    (demand : ∀ g, (D.cyclicBanks ha hn hc g).e * (D.cyclicBanks ha hn hc g).k -
      (r-size r g-size r (reverse g ⟨0,by omega⟩)) ≤
        (Finset.sum Finset.univ (fun v => (D.cyclicPairs ha hn hc hp hs g).primaryWeight
          (D.paint (reverse g ⟨1, by omega⟩)) v - 1)) +
        (Finset.sum Finset.univ (fun v => (D.cyclicPairs ha hn hc hp hs g).secondaryWeight
          (D.paint (reverse g ⟨2, by omega⟩)) v - 1))) :
    GridSpan a b c r
```

## CenteredSeparated.lean
[固定ソース](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-18/PaperProofFromH3-ExactChart/Supplement/Checked/CenteredSeparated.lean) / blob efd3bf06f1efc600607a14d34c50975b58e99577 / SHA256 6d88813d4ae1a2659919bf57bab958a52d723223ffc93fb4cdb27a498fe49b6a

```lean
theorem grid_of_separated_numerical (D : Plan a b r) (ha : 4 ≤ a) (hn : D.next = succ)
    (hc : ∀ g : Fin a, size r g + size r (reverse g ⟨0, by omega⟩) ≤ c)
    (hp : ∀ g, size r (reverse g ⟨1, by omega⟩) ≤ (D.cyclicBanks ha hn hc g).e)
    (hs : ∀ g, size r (reverse g ⟨2, by omega⟩) ≤ (D.cyclicBanks ha hn hc g).e)
    (room : ∀ g, size r (reverse g ⟨1,by omega⟩) + size r (reverse g ⟨2,by omega⟩)
      ≤ (D.cyclicBanks ha hn hc g).e)
    (slope : ∀ g, D.diff (reverse g ⟨1,by omega⟩) < (D.cyclicBanks ha hn hc g).k ∧
      D.diff (reverse g ⟨2,by omega⟩) < (D.cyclicBanks ha hn hc g).k)
    (demand : ∀ g, (D.cyclicBanks ha hn hc g).e * (D.cyclicBanks ha hn hc g).k -
      (r-size r g-size r (reverse g ⟨0,by omega⟩)) ≤
        (Finset.sum Finset.univ (fun v => (D.cyclicPairs ha hn hc hp hs g).primaryWeight
          (D.paint (reverse g ⟨1, by omega⟩)) v - 1)) +
        (Finset.sum Finset.univ (fun v => (D.cyclicPairs ha hn hc hp hs g).secondaryWeight
          (D.paint (reverse g ⟨2, by omega⟩)) v - 1))) :
    GridSpan a b c r
```

## OuterNearReceiverMinor54.lean
[固定ソース](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave80/OuterNearReceiverMinor54.lean) / blob 2287faa5227d31515a206a55f7d36f34036f8e7b / SHA256 8a88f2724a59fbbf0a8db7f8e141fc5455632f43c7cefd1fb1ae0aa4b33cf3fc

```lean
theorem lift_normalized_minor {F I : Type} [Field F] [Infinite F]
    [Fintype I] [DecidableEq I]
    (M L N : Matrix I I F[X]) (order : I → ℕ)
    (hrows : L * M = Matrix.of (fun i j => (X : F[X]) ^ order i * N i j))
    (hzero : (N.map (evalRingHom 0)).det ≠ 0) (extra : Finset F) :
    ∃ t : F, t ≠ 0 ∧ t ∉ extra ∧ (M.map (evalRingHom t)).det ≠ 0
```

## ProjectiveDominantAfterRadials108.lean
[固定ソース](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave108GeometryTail/ProjectiveNumeric/ProjectiveDominantAfterRadials108.lean) / blob 826efff37f54f7a27cbad23d820ee990b1d9ebc5 / SHA256 01b4be3a5f2705ba26985ccfca112c47f86944045662beb95babaf86f9844f91

```lean
theorem projective_record_after_radials_of_P (K : Type*) [Field K] [Infinite K]
    {a b k d E : ℕ} (q : Fin b → ℕ)
    (hk : 3 ≤ k) (hka : k < a) (hab : a ≤ b) (hda : d ≤ a)
    (hpos : ∀ i, 1 ≤ q i) (hq : ∀ i, q i ≤ d) (hE : ∑ j,q j = E+k)
    (hP : ∀ i : Fin b, ∃ p u : {j : Fin b // j ≠ i} → ℕ,
      QuotasP a k d (fun j => q j.val) p u) :
    ProjectiveDescended K a b k E q
```

```lean
theorem projective_record_after_radials_of_cuts (K : Type*) [Field K] [Infinite K]
    {a b k d E : ℕ} (q : Fin b → ℕ)
    (hk : 3 ≤ k) (hka : k < a) (hab : a ≤ b) (hd : 2 ≤ d) (hda : d ≤ a)
    (hpos : ∀ i, 1 ≤ q i) (hq : ∀ i, q i ≤ d) (hE : ∑ j,q j = E+k)
    (hc : ∀ i : Fin b, ∃ δ : {j : Fin b // j ≠ i} → ℕ,
      CapacityP a k d (fun j => q j.val) δ) :
    ProjectiveDescended K a b k E q
```

## ProjectiveDescendedContact142.lean
[固定ソース](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-18/PaperProofFromH3-ExactChart/Checked/ProjectiveDescendedContact142.lean) / blob 1ef7a2e8fab04d5c7e336685930029dc67c6794b / SHA256 4dfb3a5779e9fe11355b97c2d1c259ba85b5c08d84af3b600bbcf61ebb0f68f8

```lean
theorem actual_projective_descended_contact_dense142
    (es : H ↪ C) (Y : Matrix C C K) (hY : Y.det≠0)
    (sel : R ↪ Rim H L C) (e : (H⊕R)⊕W ≃ Rim H L C)
    (d : ℕ) (hRank : ∀ s : MarkedState141 K (H⊕R) (Axis H L) C J, s.jac.rank≤d)
    (b : MarkedState141 K (H⊕R) (Axis H L) C J) (hb : b.good d)
    (hLong : Fintype.card (Axis H L)+Fintype.card C<Fintype.card J+2)
    (hDef : d+2*Fintype.card (H⊕R) <
      Fintype.card ((H⊕R) × Arms139 (Axis H L) C J))
    (hOutside : Fintype.card (H⊕R)-1 ≤ (Fintype.card (Axis H L)-1)*(Fintype.card C-1))
    (hDense : ∀ f : MvPolynomial (W × Retained (radialMarks (L:=L) es)) K, f≠0 →
      ∃ record ∈ descendedRecordSet es sel Y W, MvPolynomial.eval record f≠0) :
    ∀ f : MvPolynomial (W × Retained (radialMarks (L:=L) es)) K, f≠0 →
    ∃ (F : NormalizedFrameData142 K (H⊕R) (Axis H L) C W (Retained (radialMarks (L:=L) es)))
      (a : MarkedState141 K (H⊕R) (Axis H L) C J),
      a.good d ∧ CertifiedReferenceFrame142 es Y F ∧ normalizedRecordChart142 F a ∧ MvPolynomial.eval (normalizedRecord142 F a) f≠0 ∧
      let R₀ := actualRadialSpan139 a.x a.y
      let T₀ := fun i : H⊕R => (LinearMap.range
        (markerTest140 (a.x i) (a.y i)).transpose.mulVecLin).map R₀.mkQ
      let S := (actualPairContactSum139 a.x a.y a.z a.f).map R₀.mkQ
      let Pflat := (pairSupportPerp139 a.f).map R₀.mkQ
      let Z := S.dualAnnihilator
      let P := Pflat.dualAnnihilator
      let B_i := fun i : H⊕R => T₀ i ⊓ Pflat
      P ≤ Z ∧
        ((conormalMatrix139 a.f).rank < Fintype.card J → P = Z) ∧
        (∀ i : H⊕R, T₀ i ⊓ S = B_i i) ∧
        ∀ i : H⊕R, finrank K ((Z ⊓ (T₀ i).dualAnnihilator) :
          Submodule K (Module.Dual K ((Axis H L × C → K) ⧸ R₀))) +
          (finrank K (T₀ i) - finrank K (B_i i)) = finrank K Z
```

## CoreFanPointwisePhysicalUpper566.lean
[固定ソース](https://github.com/miracleyacchi-lab/open-math-research/blob/32066b278cf308f941c30ba94b67afad085b5cc6/Friedland/Workstreams/RECT-H3/2026-12-19/Lean-Item4-Checkpoint/src/CoreFanPointwisePhysicalUpper566.lean) / blob 9874763450a05ec82368f3718cb40af5ba746cc8 / SHA256 0c9126aab6a6c2e98a16d3b64b32f6edac62b553420d4a0d95480900ddf5923c

```lean
theorem physical_pointwise_rank_upper566 {K U T X W Z : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup T] [Module K T]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    (R : T →ₗ[K] W) (motion : X →ₗ[K] W) (flag : X →ₗ[K] Z) (dZ : U →ₗ[K] Z)
    (hReal : ∀ v, ∃ x, R v+motion x=0)
    (hVertical : ∀ u, ∃ x, motion x=0 ∧ flag x=dZ u) :
    finrank K (range R)+finrank K (range dZ)≤finrank K X
```

## HigherSameRealizedCharge143.lean
[固定ソース](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-18/PaperProofFromH3-TwoColourAndActualCharge/Checked/HigherSameRealizedCharge143.lean) / blob 569078579f32d26139ecc4140505611cfce467cc / SHA256 e04fbe19a36fc1f06845b2e0e30dfa60a22aec2be5ce4dae3561d8642a48eae5

```lean
theorem higher_pointwise_comparison_of_actual_charge143
    (record : T →ₗ[K] L) (flag : T →ₗ[K] Z)
    (gale : U →ₗ[K] T) (hVertical : record.comp gale=0)
    (hRecord : Function.Surjective record)
    (dZ : U →ₗ[K] Z₀) (chart : Z₀ ≃ₗ[K] Z)
    (hChart : flag.comp gale=chart.toLinearMap.comp dZ)
    (linearize : C →ₗ[K] W) (hConstraints : Function.Surjective linearize)
    (actual : T →ₗ[K] C) (hActual : linearize.comp actual=0)
    (forget : C →ₗ[K] L × Z) (hForget : forget.comp actual=record.prod flag)
    (rw cp budget overhead fee : ℕ)
    (hCharge : 1+rw≤finrank K (LinearMap.range dZ)+cp)
    (hSpace : finrank K C≤finrank K L+budget+overhead)
    (hCost : overhead+fee≤finrank K W) :
    fee+((1+rw)-cp)≤budget
```

## CoreFanMotionRowRange294.lean
[固定ソース](https://github.com/miracleyacchi-lab/open-math-research/blob/32066b278cf308f941c30ba94b67afad085b5cc6/Friedland/Workstreams/RECT-H3/2026-12-19/Lean-Item4-Checkpoint/src/CoreFanMotionRowRange294.lean) / blob 0abefa315508a522b031ef90b1eba5965b1d3357 / SHA256 f47257e97e2ae6267aefe757cf4f028167f80b1def6fa213ebf68344689e8577

```lean
theorem support_rows_in_gale_range294
    (B : (i : R) → C i → V → K)
    (Γ : Matrix H R K) (f : Matrix ((i : R) × C i) Unit K)
    (hΓ : Γ.rank=Fintype.card H)
    (hmax : ∀ Λ : Matrix H R K, Λ.rank=Fintype.card H →
      (fixedPairGale B Λ).rank≤(fixedPairGale B Γ).rank)
    (hf : fixedPairGale B Γ*f=0)
    (v : H × V → K) (hv : ∀ h, (fun x => v (h,x))∈Support131 B f) :
    v ∈ LinearMap.range (fixedPairGale B Γ).mulVecLin
```

## CoreFanMotionSupportRank297.lean
[固定ソース](https://github.com/miracleyacchi-lab/open-math-research/blob/32066b278cf308f941c30ba94b67afad085b5cc6/Friedland/Workstreams/RECT-H3/2026-12-19/Lean-Item4-Checkpoint/src/CoreFanMotionSupportRank297.lean) / blob 4855bb2afe40df51a3a3bb5fb7aab7aaf0a0f034 / SHA256 96cb11c57667ba696178a1e7709b005f856ffb967ff72b47777fe54f4d3e276f

```lean
theorem actual_support_rank297
    (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f : Matrix ((i : R) × C i) Unit K)
    (r : Support131 B f →ₗ[K] (R → K))
    (hr : (pairValues B f).mulVecLin.rangeRestrict.comp r = LinearMap.id)
    (hΓ : Γ.rank = Fintype.card H)
    (hmax : ∀ Λ : Matrix H R K, Λ.rank = Fintype.card H →
      (fixedPairGale B Λ).rank ≤ (fixedPairGale B Γ).rank)
    (hSupport : ∀ (Λ : Matrix H R K) (f' : Matrix ((i : R) × C i) Unit K),
      Λ.rank = Fintype.card H → (fixedPairGale B Λ).rank = (fixedPairGale B Γ).rank →
      fixedPairGale B Λ * f' = 0 → (pairValues B f').rank ≤ (pairValues B f).rank)
    (hf : fixedPairGale B Γ * f = 0)
    (w : ℕ) (hw : w ≤ finrank K (Support131 B f))
    (hc : Fintype.card H ≤ Fintype.card R)
    (hFibres : ∀ i, finrank K ((Support131 B f).comap (pairFrame133 B i)) =
      finrank K (Support131 B f)-w) :
    finrank K (LinearMap.range (supportMotion133 B Γ f r))+
      (Fintype.card R-Fintype.card H)*finrank K (Support131 B f) =
      finrank K (LinearMap.ker (fixedPairGale B Γ).mulVecLin)+Fintype.card R*w
```

## CoreFanMotionGaleMax351.lean
[固定ソース](https://github.com/miracleyacchi-lab/open-math-research/blob/32066b278cf308f941c30ba94b67afad085b5cc6/Friedland/Workstreams/RECT-H3/2026-12-19/Lean-Item4-Checkpoint/src/CoreFanMotionGaleMax351.lean) / blob 3cb277430d2e4477a81e7ac9c99cdc14fcd66aa1 / SHA256 d201eca9a367b968feb308227dfb066706c13116a701445142c94e804087b958

```lean
theorem literal_max_implies_gale_max351 {a b c r : ℕ} {H : Type*}
    [Fintype H] [DecidableEq H]
    (s : H ⊕ Fin c ≃ Fin r) (m : Mark293 a b c r)
    (hMax : ∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank)
    (hS : IsUnit ((literalThird343 s m).submatrix _root_.id Sum.inr).det)
    {D : H ⊕ Fin c → Type*} [∀ i,Fintype (D i)]
    (bas : (i : H ⊕ Fin c) → Basis (D i) ℂ (seedPairSpace343 m (s i))) :
    let Γ := normalizedSeedGale341 (literalThird343 s m)
    ∀ Λ : Matrix H (H ⊕ Fin c) ℂ, Λ.rank=Fintype.card H →
      (fixedPairGale (fun i j => (bas i j).val) Λ).rank≤
        (fixedPairGale (fun i j => (bas i j).val) Γ).rank
```

## SmallDeficit87.lean
[固定ソース](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave87/SmallDeficit87.lean) / blob 6d214a8599d55f2bb79adec3d1831c595fef63bc / SHA256 d56d87e406a9be9c0856bae152ef1decb1376e64c4e4637143760951010d9544

```lean
theorem exact_split : SmallDeficitField ↔ LongSecond ∧ LongThird
```

## PaperOrder126.lean
[固定ソース](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-LeanOrder/Order/PaperOrder126.lean) / blob 131cd5df7c77d6d8fffca8960f278c254b52b85d / SHA256 e8d615124c01f145770502897370d4bfaa6c232640550a553aca81a540a653d3

```lean
theorem literal_h3_iff_paperRows (m : Middle) : Reference.H3 ↔ PaperRows full
```

```lean
theorem literal_child_iff_paperRows (m : Middle) : Reference.H2 ↔ PaperRows child
```

## ReferenceExclusionsSlim136.lean
[固定ソース](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-LeanImplementation/Early/ReferenceExclusionsSlim136.lean) / blob 41fb977d2fb17dba2e90945991c2b1e53366d33a / SHA256 e958e7260c1a8e0b388ecce1da10d988286307524bcb19bc561df2fce6a277cf

```lean
theorem reference_h3_iff_child_slim136 : Reference.H3 ↔ Reference.H2
```

## 互換性を保つ10欄の全型

```lean
structure PaperRows (P : Scope) : Prop where
  early : ∀ {a b c}, Need P a b c → c ≤ L a b + 4 → Goal a b c
  firstAxes : ∀ {a b c}, Need P a b c → a ≤ 12 → L a b + 5 ≤ c → Goal a b c
  smallDeficit : ∀ {a b c}, Need P a b c → 13 ≤ a → L a b + 5 ≤ c →
    deficit a b c ≤ 3*b → Goal a b c
  largeFirst : ∀ {a b c}, Late P a b c → 48 ≤ a → Goal a b c
  smallWide : ∀ {a b c}, Late P a b c → a ≤ 24 → 65 ≤ b → Goal a b c
  outer : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → 400*a ≤ b → Goal a b c
  braid : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → 4*a ≤ b → b < 400*a →
    c ≤ L a b + b → Goal a b c
  projective : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → 4*a ≤ b → b < 400*a →
    L a b + b < c → Goal a b c
  centered : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    c + 6 ≤ 2*L a b → Goal a b c
  upper47 : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    2*L a b ≤ c + 5 → Goal a b c

```
