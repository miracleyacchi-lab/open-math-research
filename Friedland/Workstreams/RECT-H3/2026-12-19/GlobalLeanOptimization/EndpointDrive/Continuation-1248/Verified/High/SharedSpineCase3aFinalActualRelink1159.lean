import SharedSpineCase3aLiteralWitnesses
import SharedSpineCase3aSchubertFromFixedPMaximumRelink1159
import SharedSpineCase3aGridFromNativePoint
import SharedSpineActualNativeJ
import SharedSpineCriticalMoreLabels

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap MvPolynomial

private theorem raw_eval_coordinate {a b c : ℕ} (N : RawIndex a b c → ℂ)
    (i : Fin a) (j : Fin b) (k : Fin c) :
    rawNormal N (Pi.single k 1) (radial (Pi.single i 1) (Pi.single j 1)) = N (i,j,k) := by
  rw [rawNormal_apply,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp [radial,Pi.single_apply,eq_comm]

set_option maxHeartbeats 3400000 in
/-- Case 3a: literal maximum, actual locality and exterior minors, exact
radical dimensions, numerical Schubert incidence and the verified charge. -/
theorem actual_case3a_grid
    [IsAlgClosed ℂ] {a b c : ℕ} (hs : Strict a b c) (ha : 13 ≤ a)
    (hF : L a b + 10 ≤ deficit a b c) (hHalf : 2*(deficit a b c-b) ≤ b) :
    GridSpan a b c (expected a b c) := by
  classical
  by_contra hn
  let r := expected a b c
  let E := deficit a b c
  let f := E-L a b
  let d := f+(a-2)
  let k := halfK b d (a-2) f
  have hL : L a b = (a-1)+(b-1) := by
    have h := hs.ordered₁
    unfold L
    omega
  have hd : d=E-b := by dsimp only [d,f,E]; have h := hs.ordered₁; omega
  have hcr : c < r := critical_more_labels_than_third hs.first hs.ordered₁ hs.ordered₂ hs.upper
  have har : a ≤ r := hs.ordered₁.trans (hs.ordered₂.le.trans hcr.le)
  let pa : Fin a := ⟨0,by omega⟩
  let pb : Fin b := ⟨0,by have h := hs.ordered₁; omega⟩
  let U := rawPairZeroChart pa pb
  let bU := Module.finBasis ℂ U
  let Z := ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ⊕ (Fin r × Fin c)
  let X (i : Fin r) (j : Fin a) : MvPolynomial Z ℂ := MvPolynomial.X (.inl (.inl (i,j)))
  let Y (i : Fin r) (j : Fin b) : MvPolynomial Z ℂ := MvPolynomial.X (.inl (.inr (i,j)))
  let Z₃ (i : Fin r) (j : Fin c) : MvPolynomial Z ℂ := MvPolynomial.X (.inr (i,j))
  let x (v : Z → ℂ) i j := eval v (X i j)
  let y (v : Z → ℂ) i j := eval v (Y i j)
  let z (v : Z → ℂ) i j := eval v (Z₃ i j)
  let A := originalNormalMvMatrix X Y Z₃
  have hA v : A.map (eval v) = originalNormalMatrix (x v) (y v) (z v) :=
    originalNormalMvMatrix_eval X Y Z₃ v
  obtain ⟨μ,p,n,q,hq,er,ec,P,Nmax,hB,hNmax,hMax,hMaxN,hGood,hRank⟩ :=
    actual_case3a_original_max_conormal a b c
  let : Fintype q := hq
  let N (v : Z → ℂ) (u : q → ℂ) := P.map (eval v) *ᵥ u
  let B := (A.submatrix (fun t => er (.inl t)) (fun t => ec (.inl t))).det
  let Xsp := (Matrix.of (fun i : Fin a => X (Fin.castLE har i))).det
  have hxdet (v : Z → ℂ) :
      eval v Xsp = (Matrix.of (fun i : Fin a => x v (Fin.castLE har i))).det :=
    (eval v).map_det _
  have hXsp : Xsp ≠ 0 := by
    let v : Z → ℂ := Sum.elim (Sum.elim (fun (t : Fin r × Fin a) =>
      if t.1 = Fin.castLE har t.2 then 1 else 0) (fun _ => 0)) (fun _ => 0)
    have hv : Matrix.of (fun i : Fin a => x v (Fin.castLE har i)) = 1 := by
      ext i j
      simp [x,X,v,Matrix.one_apply]
    have hval : eval v Xsp = 1 := by rw [hxdet,hv,Matrix.det_one]
    exact fun h => one_ne_zero (hval.symm.trans (by rw [h,map_zero]))
  let G := B * Xsp
  have hG : G ≠ 0 := mul_ne_zero hB hXsp
  have hBG (v : Z → ℂ) (hv : eval v G ≠ 0) : eval v B ≠ 0 :=
    left_ne_zero_of_mul (by simpa only [G,map_mul] using hv)
  have hGood' (v : Z → ℂ) (hv : eval v G ≠ 0) : (A.map (eval v)).rank = μ ∧
        (∀ u, A.map (eval v) *ᵥ N v u = 0) ∧
        ∀ N', A.map (eval v) *ᵥ N' = 0 → ∃ u, N v u = N' :=
    hGood v (hBG v hv)
  have hRank' (v : Z → ℂ) (u : q → ℂ) (hv : eval v G ≠ 0) (hu : eval (Sum.elim v u) Nmax ≠ 0) :
      finrank ℂ (LinearMap.range (rawNormal (N v u))) = p :=
    hRank v u (hBG v hv) hu
  obtain ⟨w,keep,rows,hWmax,hLoc,hOutside⟩ := actual_case3a_literal_witnesses hcr pa pb bU
    P G hG Nmax hNmax hMax hMaxN hGood' hRank'
  have hUpper (v : Z → ℂ) (u : q → ℂ) (i : Fin r) (hv : eval v G ≠ 0)
      (hu : eval (Sum.elim v u) Nmax ≠ 0) (hx : ∀ j, x v j pa ≠ 0) (hy : ∀ j, y v j pb ≠ 0) :
      (actual_static_support_restriction (N v u) (x v i) (y v i) (fun t => (bU t).val)).rank ≤ w :=
    hWmax _ _ _ _ hx hy (hA v ▸ (hGood' v hv).1) (hA v ▸ (hGood' v hv).2.1 u) (hRank' v u hv hu) i
  -- Protect the actual pivot coordinates also for the upper-rank input of the selector.
  let Gxy := ∏ i, X i pa * Y i pb
  have hGxy : Gxy ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  let G' := G * Gxy
  have hGate : G' ≠ 0 := mul_ne_zero hG hGxy
  have hRead (v : Z → ℂ) (hv : eval v G' ≠ 0) : eval v G ≠ 0 ∧
      ∀ i, x v i pa ≠ 0 ∧ y v i pb ≠ 0 := by
    have hh : eval v G * (∏ i : Fin r, x v i pa * y v i pb) ≠ 0 := by
      simpa only [G',Gxy,map_mul,map_prod] using hv
    exact ⟨left_ne_zero_of_mul hh, fun i =>
      mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hh) i (Finset.mem_univ _))⟩
  let lo := fun i => Exists.imp (fun _ h => Exists.imp (fun _ hu => hu.2.2) h) (hLoc i)
  let ho := fun i => Exists.imp (fun _ h => Exists.imp (fun _ hu => hu.2.2) h) (hOutside i)
  have hmUpper v u i hv hu := hUpper v u i (hRead v hv).1 hu
    (fun j => ((hRead v hv).2 j).1) (fun j => ((hRead v hv).2 j).2)
  have ha7 : 7 ≤ a := by omega
  obtain ⟨v,u,m,marks,_,_,_,_,hv,hp,hxy,hRadial,hLocalDim,hRad,hW,_,_,hOut⟩ :=
    actual_case3a_fixedP_at_original_normal_maximum hs ha7 hF hHalf pa pb bU P G' hGate
      Nmax hNmax (fun v u hv => hRank' v u (hRead v hv).1) hMax
      (fun v hv => hGood' v (hRead v hv).1) keep (fun i t => (rows i t).val)
      lo hmUpper ho 1 one_ne_zero
  let R := radialSpan (x v) (y v)
  let D i := (R.mkQ.comp (pairDLinear (x v i) (y v i))).comp U.subtype
  let V i := LinearMap.range (D i)
  have hg := (hRead v hv).1
  have hb := hBG v hg
  have hPivot : ((originalNormalMatrix (x v) (y v) (z v)).submatrix
      (fun i => er (.inl i)) (fun j => ec (.inl j))).det ≠ 0 := by
    have hEval : eval v B = ((A.map (eval v)).submatrix
      (fun i => er (.inl i)) (fun j => ec (.inl j))).det := (eval v).map_det _
    rwa [hEval,hA] at hb
  have hN : originalNormalMatrix (x v) (y v) (z v) *ᵥ N v u = 0 :=
    hA v ▸ (hGood' v hg).2.1 u
  obtain ⟨T,hT,_,hTp⟩ := actual_raw_normal_tensor_quotient (x v) (y v) (z v) (N v u) hN
  let S := LinearMap.range (TensorProduct.curry T)
  have hS : finrank ℂ S = p := hTp.trans hp
  have hE : finrank ℂ (Pair a b ⧸ R) = E := (actual_case3a_defect_and_slack hs
    (x v) (y v) (z v) (fun _ => U) hRadial hn).1
  let i₀ : Fin r := ⟨0,by omega⟩
  have hSup i : finrank ℂ (S ⊓ (V i).dualAnnihilator : Submodule ℂ (Dual ℂ (Pair a b ⧸ R))) + w = p :=
    actual_case3a_support_dimension (x v) (y v) (N v u) T hT i U bU hS (hW i)
  have hPE : p ≤ E := by
    have hle := Submodule.finrank_le S
    rw [hS,Subspace.dual_finrank_eq,hE] at hle
    exact hle
  have hwp : w ≤ p := by have hh := hSup i₀; omega
  let s := p-w
  let H := E-p
  have hps : p=w+s := by dsimp only [s]; omega
  have hEH : E=p+H := by dsimp only [H]; omega
  have hxd : (Matrix.of (fun i : Fin a => x v (Fin.castLE har i))).det ≠ 0 :=
    hxdet v ▸ right_ne_zero_of_mul (by simpa only [G,map_mul] using hg)
  have hSpanX : Submodule.span ℂ (Set.range (x v)) = ⊤ := by
    let M := Matrix.of (fun i : Fin a => x v (Fin.castLE har i))
    have hspan : Submodule.span ℂ (Set.range M.row) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [← Matrix.rank_eq_finrank_span_row M,Matrix.rank_of_det_ne_zero hxd,Module.finrank_pi]
    apply top_unique
    rw [← hspan]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨Fin.castLE har j,rfl⟩
  have hw : 0 < w := by
    by_contra! h0
    have h0' : w = 0 := by omega
    have hNN (e : Fin c → ℂ) (i : Fin r) (Y' : Fin b → ℂ) :
        rawNormal (N v u) e (radial (x v i) Y') = 0 := by
      let F := ((pairDLinear (x v i) (y v i)).comp U.subtype).dualMap.comp (rawNormal (N v u))
      have hRF : finrank ℂ (LinearMap.range F) = 0 := by
        rw [← actual_static_support_restriction_rank_eq _ _ _ U bU,hW i,h0']
      have hF : F = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hRF)
      let lambda0 := Y' pb / y v i pb
      let Y₀ := Y' - lambda0 • y v i
      let ρ : U := ⟨(0,Y₀), ⟨rfl,by change Y' pb - lambda0 * y v i pb = 0; dsimp only [lambda0]; rw [div_mul_cancel₀ _ (hxy i).2,sub_self]⟩⟩
      have he : rawNormal (N v u) e (radial (x v i) Y₀) = 0 := by
        have hh := DFunLike.congr_fun (DFunLike.congr_fun hF e) ρ
        change rawNormal (N v u) e (pairD (x v i) 0 (y v i) Y₀) = 0 at hh
        have hEq : pairD (x v i) 0 (y v i) Y₀ = radial (x v i) Y₀ := by funext j l; simp [pairD,radial]
        exact hEq ▸ hh
      have hrad := (Submodule.mem_dualAnnihilator _).mp
        (actual_raw_normal_kills_radials (x v) (y v) (z v) (N v u) hN e) _ (Submodule.subset_span ⟨i,rfl⟩)
      have hsum : radial (x v i) Y₀ + lambda0 • radial (x v i) (y v i) = radial (x v i) Y' := by
        funext j l
        simp [Y₀,radial]
        ring
      rw [← hsum,map_add,map_smul,he,hrad,smul_zero,add_zero]
    have hz (e : Fin c → ℂ) (x' : Fin a → ℂ) (y' : Fin b → ℂ) :
        rawNormal (N v u) e (radial x' y') = 0 := by
      have hx' : x' ∈ Submodule.span ℂ (Set.range (x v)) := by rw [hSpanX]; trivial
      induction hx' using Submodule.span_induction with
      | mem a ha => obtain ⟨i,rfl⟩ := ha; exact hNN e i y'
      | zero => rw [show radial (0 : Fin a → ℂ) y' = 0 by funext i j; simp [radial],map_zero]
      | add x₁ x₂ _ _ h₁ h₂ =>
        rw [show radial (x₁+x₂) y' = radial x₁ y'+radial x₂ y' by funext j l; simp [radial,add_mul],
          map_add,h₁,h₂,add_zero]
      | smul q₀ x' _ h' =>
        rw [show radial (q₀ • x') y' = q₀ • radial x' y' by funext j l; simp [radial,mul_assoc],
          map_smul,h',smul_zero]
    have hNz : N v u = 0 := by
      funext ⟨i,j,l⟩
      change N v u (i,j,l)=0
      rw [← raw_eval_coordinate (N v u) i j l]
      exact hz _ _ _
    have hpz : p = 0 := by
      have hp' : finrank ℂ (LinearMap.range (rawNormal (N v u))) = p := hp
      have hzN : rawNormal (0 : RawIndex a b c → ℂ) = 0 := by
        apply LinearMap.ext
        intro K
        apply LinearMap.ext
        intro W
        change rawNormal (0 : RawIndex a b c → ℂ) K W = 0
        rw [rawNormal_apply]
        simp
      rw [hNz,hzN,LinearMap.range_zero,finrank_bot] at hp'
      exact hp'.symm
    apply hn
    apply grid_of_original_normal_ker_bot (x v) (y v) (z v)
    apply le_antisymm _ bot_le
    intro N₁ hN₁
    have hRank₁ := hMaxN _ _ _ N₁ (hA v ▸ (hGood' v hg).1) (LinearMap.mem_ker.mp hN₁)
    rw [hpz] at hRank₁
    have hMap : rawNormal N₁ = 0 := LinearMap.range_eq_bot.mp
      (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hRank₁))
    change N₁=0
    funext ⟨i,j,l⟩
    change N₁ (i,j,l)=0
    rw [← raw_eval_coordinate N₁ i j l,hMap]
    rfl
  have hvDim (i : Fin r) : finrank ℂ (V i) = (a-1)+(b-1) := hLocalDim i
  have hInter : finrank ℂ (S ⊓ (V i₀).dualAnnihilator : Submodule ℂ (Dual ℂ (Pair a b ⧸ R))) = s := by
    have hv := hSup i₀
    have he : s+w=p := by omega
    exact Nat.add_right_cancel (hv.trans he.symm)
  have hsDom : s ≤ f := by
    have hh := Subspace.finrank_add_finrank_dualAnnihilator_eq (V i₀)
    rw [hE,hvDim i₀,← hL] at hh
    have hfd : finrank ℂ (V i₀).dualAnnihilator = f := by
      dsimp only [f]
      exact Nat.eq_sub_of_add_eq (by simpa only [Nat.add_comm] using hh)
    have hle := Submodule.finrank_mono (inf_le_right :
      S ⊓ (V i₀).dualAnnihilator ≤ (V i₀).dualAnnihilator)
    change finrank ℂ (S ⊓ (V i₀).dualAnnihilator : Submodule ℂ (Dual ℂ (Pair a b ⧸ R))) ≤
      finrank ℂ (V i₀).dualAnnihilator at hle
    rw [hInter,hfd] at hle
    exact hle
  have hWL : w ≤ L a b := by
    have hsub := schubert_dual_intersection_dimension (V i₀) S.dualCoannihilator
    have hH := Subspace.finrank_add_finrank_dualCoannihilator_eq S
    rw [hE,hS] at hH
    have hh : finrank ℂ S.dualCoannihilator = H := Nat.add_left_cancel (hH.trans hEH)
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq,inf_comm (V i₀).dualAnnihilator,
      hvDim i₀,← hL,hE,hInter,hh] at hsub
    omega
  let Bn := f-s
  have hBf : s+Bn+L a b=E := by dsimp only [Bn,f] at *; dsimp only [E] at *; omega
  have hTm := same_support_schubert_plane_of_local_support
    (E := E) (p := p) (H := H) (L := L a b) (w := w) (m := 0) (j := L a b-w) (s := s)
    (fun _ : Fin 1 => V i₀) S hE hS hEH (fun _ => by rw [hL]; exact hvDim i₀)
    (fun _ => by have hh := hSup i₀; omega) hps (by omega)
  have hRadle : m ≤ L a b-w := by
    let J := (actualRawJ (x v i₀) (y v i₀) (z v i₀) (rawNormal (N v u)) U).map (D i₀)
    have hsub : J ≤ V i₀ ⊓ S.dualCoannihilator :=
      le_inf (fun _ ⟨q',_,he⟩ => ⟨q',he⟩) (actualRawJ_image_le_quotient_support _ _ _ _ T hT i₀ U)
    have hh := Submodule.finrank_mono hsub
    change m ≤ _
    have hm : finrank ℂ J=m := hRad i₀
    rw [hm,← hTm.2 0,zero_add] at hh
    exact hh
  let j := L a b-w-m
  have hDepth : m+j+w=(a-1)+(b-1) := by dsimp only [j]; omega
  have hSch := actual_case3a_schubert_from_fixedP_maximum hs ha7 hF hHalf pa pb bU
    P G' hGate Nmax hNmax (fun v u hv => hRank' v u (hRead v hv).1) hMax
    (fun v hv => hGood' v (hRead v hv).1) keep (fun i t => (rows i t).val)
    lo hmUpper ho hEH hps hBf hWL
  have hK : k * (m+j) * s ≤ p*H := by
    change k * (L a b-w) * s ≤ p*H at hSch
    rw [show m+j=L a b-w by dsimp only [j]; omega]
    exact hSch
  have hwc : w ≤ c := by
    rw [← hW i₀]
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_width
      (actual_static_support_restriction (N v u) (x v i₀) (y v i₀) (fun t => (bU t).val))
  have hwi : w < r := hwc.trans_lt hcr
  let ow : {i : Fin r // i ∉ Set.range keep} := Classical.choice
    (by
      by_contra! hn
      have hsur : Function.Surjective keep := by
        intro i
        by_contra! h
        exact hn.false ⟨i,fun ⟨j,hj⟩ => h j hj⟩
      have hh := Fintype.card_le_of_surjective keep hsur
      simp only [Fintype.card_fin] at hh
      omega)
  apply hn
  apply actual_case3a_grid_from_native_point hs ha hF hHalf (x v) (y v) (z v)
    (fun _ => pa) (fun _ => pb) (fun i => (hxy i).1) (fun i => (hxy i).2) (N v u)
    er ec hPivot hN hMax hMaxN hp keep ow (fun _ => bU) rows hOut hW hWmax
    hw hDepth hps hEH
  · simpa only [k,hd] using hK
  · exact hRadial
  · exact hLocalDim
  · exact hRad

#print axioms actual_case3a_grid
end RectangularH3.SharedSpine.Literal
