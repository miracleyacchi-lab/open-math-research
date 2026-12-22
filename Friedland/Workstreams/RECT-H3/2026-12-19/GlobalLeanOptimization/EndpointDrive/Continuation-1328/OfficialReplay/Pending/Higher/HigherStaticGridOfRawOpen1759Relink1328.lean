import SharedSpineCase3aLiteralWitnesses
import HigherActualPositiveSupport1828
import HigherActualSchubertFromRawOpen1759Relink1328
import SharedSpineCase3aFormula4AtNativePoint
import SharedSpineCase3aActualDefectAndSlack
import SharedSpineActualNativeJ
import SharedSpineCriticalMoreLabels

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap MvPolynomial RectangularH3.LowDeficit

set_option maxHeartbeats 3400000 in
/-- Static HIGHER: literal maximum, actual locality and exterior minors,
exact radical dimensions and numerical Schubert incidence on that same
configuration. The preceding physical raw-open theorem supplies the sole
geometry not shared with the original maximum-conormal construction. -/
theorem higher_static_grid_of_actual_raw_open1759
    {a b c k : ℕ} (hs : Strict a b c)
    (hEpos : L a b < deficit a b c) (hEbound : deficit a b c ≤ 2 * L a b)
    (hEc : deficit a b c < c)
    (hOpp :
      let Lq : ℚ := L a b
      let f : ℚ := (deficit a b c - L a b : ℕ)
      (1+f/Lq)*(1/(1-Lq/c)+f/Lq) ≤ (k:ℚ)*(f/Lq))
    (rawOpen :
      let r := expected a b c
      let E := deficit a b c
      let f := E - L a b
      let Z := ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ⊕ (Fin r × Fin c)
      ∀ (pa : Fin a) (pb : Fin b) (Q : MvPolynomial (Fin k × Fin E × Fin f) ℂ),
        Q ≠ 0 → Nonempty (@HigherActualRawGS1732 Z a b r k E f pa pb
          ⟨Sum.inl,Sum.inl_injective⟩ Q)) :
    GridSpan a b c (expected a b c) := by
  classical
  by_contra hn
  let r := expected a b c
  let E := deficit a b c
  let f := E-L a b
  have hL : L a b = (a-1)+(b-1) := by
    have ha := hs.first
    have h := hs.ordered₁
    unfold L
    omega
  have hcr : c < r := critical_more_labels_than_third hs.first hs.ordered₁ hs.ordered₂ hs.upper
  have har : a ≤ r := hs.ordered₁.trans (hs.ordered₂.le.trans hcr.le)
  have ha := hs.first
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
  let Qone : MvPolynomial (Fin k × Fin E × Fin f) ℂ := 1
  obtain ⟨pkt⟩ := rawOpen pa pb Qone one_ne_zero
  obtain ⟨v,u,m,_,_,_,_,_,hv,hp,hxy,hRadial,hLocalDim,hRad,hW,_,_,hOut⟩ :=
    higher_actual_native_same_point1759 hs pa pb bU P G' hGate
      Nmax hNmax (fun v u hv => hRank' v u (hRead v hv).1) hMax
      (fun v hv => hGood' v (hRead v hv).1) keep (fun i t => (rows i t).val)
      lo hmUpper ho Qone pkt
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
  have hw : 0 < w :=
    higher_actual_positive_support1828 (x v) (y v) (z v) pa pb (fun i => (hxy i).2)
      bU (N v u) hN hW hSpanX hp
      (fun N' hN' => hMaxN _ _ _ N' (hA v ▸ (hGood' v hg).1) hN') hn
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
  have hSch := higher_actual_schubert_from_raw_open1759 hs pa pb bU
    P G' hGate Nmax hNmax (fun v u hv => hRank' v u (hRead v hv).1) hMax
    (fun v hv => hGood' v (hRead v hv).1) keep (fun i t => (rows i t).val)
    lo hmUpper ho (rawOpen pa pb) hEH hps hBf hWL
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
  have hpC : p < c := hPE.trans_lt hEc
  have hLc : (a-1)+(b-1) < c := by omega
  have hLpos : 0 < (a-1)+(b-1) := by have := hs.ordered₁; omega
  have hfpos : 0 < f := by dsimp only [f,E]; omega
  have hfL : f ≤ (a-1)+(b-1) := by dsimp only [f,E]; omega
  obtain ⟨hEq,hν0,hν,hσ⟩ := actual_case3a_defect_and_slack hs
    (x v) (y v) (z v) (fun _ => U) hRadial hn
  have hσ' := hσ
  rw [hL] at hσ'
  have hBudget : E = (a-1)+(b-1)+f := by dsimp only [f,E]; omega
  have hI := actual_case3a_formula4_at_native_point
    (x v) (y v) (z v) (fun _ => pa) (fun _ => pb)
    (fun i => (hxy i).1) (fun i => (hxy i).2) (N v u) er ec hPivot hN hMax hMaxN
    hp hpC keep ow (fun _ => bU) rows hOut hW hWmax
    hLpos hLc hfpos hfL hw hν0 hDepth hBudget hps hK
    hLocalDim hRad hEq hEH hν hσ'
  have hRev : (1+(f:ℚ)/(L a b:ℚ))*(1/(1-(L a b:ℚ)/c)+(f:ℚ)/(L a b:ℚ)) ≤
      (k:ℚ)*((f:ℚ)/(L a b:ℚ)) := hOpp
  rw [hL] at hRev
  exact not_lt_of_ge hRev hI

#print axioms higher_static_grid_of_actual_raw_open1759
end RectangularH3.SharedSpine.Literal
