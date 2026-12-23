import X2LongAlignedLiteralSchedule1442
import EvenDivisorAligned1405
import FourIntervalCoefficients1338
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace RectangularH3.X2
open Polynomial Matrix RectangularH3.Four.V24
open scoped BigOperators Polynomial Matrix
open Module

private theorem long_interval_eval_dot1442 {l : ℕ} (X : ℕ→Fin l→ℂ)
    (a q : ℕ) (t : ℂ) (z : Fin l→ℂ) :
    dotProduct z (fun j=>(intervalPoly1338 X a q j).eval t) =
      ∑ s ∈ Finset.range q,t^s*(∑ j,X (a+s) j*z j) := by
  unfold dotProduct intervalPoly1338
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_monomial,Finset.mul_sum]
  rw [Finset.sum_comm,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Actual full conormal rank in the aligned long branch of §8.38,
P=q*l, K=w+m*q≤p. The original labels Fin p⊕Fin e use the same
slope/velocity/third vectors for every ordinary and difference row.
The last interval is short or complete; no eta deformation is needed. -/
theorem x2_long_aligned_full_literal1442
    {p e l q w m : ℕ} (hl : 0<l) (hq : 0<q) (hw : 0<w) (hwq : w≤q)
    (hP : p+e=q*l) (hK : w+m*q≤p) :
    let K := w+m*q
    ∃ A : LiteralDonor0134 ℂ (Fin p) (Fin e) (Fin K) (Fin l),
      ∃ W : Fin m→Fin p→ℂ,
      Function.Injective A.slope ∧ (∀ h,A.slope h≠0) ∧
      LinearIndependent ℂ W ∧ (∀ a,∑ j,W a j=0) ∧
      ∀ X : Fin K×Fin l→ℂ,
        (∀ h,longPair1442 X (ordinary0134 A h)=0) →
        (∀ a h,longPair1442 X (primaryDifference0134 A h (W a))=0) →
        X=0 := by
  classical
  intro K
  obtain ⟨t,z,hti,ht0,_hz,hInterp⟩ := aligned_interval_test1405 hl hq
  let E : Fin p⊕Fin e ≃ Fin (q*l) := finSumFinEquiv.trans (finCongr hP)
  let sl := t ∘ E
  let zz := z ∘ E
  have hs : Function.Injective sl := hti.comp E.injective
  obtain ⟨A,coeff,W,hS,_hV,hZ,hY,hLI,hMass,hChecks⟩ :=
    x2_long_aligned_literal_schedule1442 hq hw hwq hK sl hs zz
  refine ⟨A,W,by rwa [hS],fun h=>by rw [hS]; exact ht0 (E h),hLI,hMass,?_⟩
  intro X hOrd hDiff
  let X₀ : ℕ→Fin l→ℂ := longAxisPad1442 X
  have hBlock (a : Fin m) : intervalPoly1338 X₀ (w+a.val*q) q=0 := by
    apply hInterp
    · intro u
      obtain ⟨h,rfl⟩ := E.surjective u
      rw [long_interval_eval_dot1442]
      exact hChecks X hOrd hDiff a h
    · exact interval_poly_degree1338 X₀ (w+a.val*q) q
  have hUsed (n : ℕ) (hnw : w≤n) (hnK : n<K) (j : Fin l) : X₀ n j=0 := by
    let r := n-w
    have hr : r<m*q := by dsimp [r,K] at hnK ⊢; omega
    let a : Fin m := ⟨r/q,(Nat.div_lt_iff_lt_mul hq).mpr hr⟩
    have hs' : r%q<q := Nat.mod_lt _ hq
    have hEq : w+a.val*q+r%q=n := by
      change w+(r/q)*q+r%q=n
      have hh := Nat.div_add_mod r q
      rw [Nat.mul_comm] at hh
      dsimp [r] at *
      omega
    have hCoeff := congrArg (fun f : Fin l→ℂ[X] => (f j).coeff (r%q)) (hBlock a)
    rw [interval_poly_coeff1338,if_pos hs',hEq] at hCoeff
    simpa using hCoeff
  have hPadZero (n : ℕ) (hn : w≤n) (j : Fin l) : X₀ n j=0 := by
    by_cases h : n<K
    · exact hUsed n hn h j
    · simp [X₀,longAxisPad1442,h]
  let F : Fin l→ℂ[X] :=
    fun j=>∑ i : Fin p,X₀ i.val j • hornerPoly0203 coeff i.val
  have hF : F=0 := by
    apply hInterp
    · intro u
      obtain ⟨h,rfl⟩ := E.surjective u
      have hYcol : ordinary0134 A h =
        ∑ i : Fin p,basicHorner0203 coeff p i (sl h) •
          (fun ij : Fin K×Fin l=>longAxisBasis1442 i.val ij.1 * zz h ij.2) := by
        funext ij
        rw [ordinary0134,hY,hZ]
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
      have ho := congrArg (longPair1442 X) hYcol
      simp only [map_sum,map_smul,long_pair_axis1442,smul_eq_mul,hOrd h] at ho
      change dotProduct (zz h) (fun j=>(F j).eval (sl h))=0
      unfold dotProduct F
      simp only [Polynomial.eval_finsetSum,Polynomial.eval_smul,
        horner_poly_eval_0203,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        _ = ∑ i : Fin p,basicHorner0203 coeff p i (sl h) *
            (∑ j,longAxisPad1442 X i.val j * zz h j) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              simp only [basicHorner0203,i.isLt,if_true]
              change zz h j * (X₀ i.val j * hornerPrefix0203 coeff (sl h) i.val) = _
              ring
        _ = 0 := ho.symm
    · intro j
      right
      have hdeg : (F j).natDegree ≤ q-1 := by
        unfold F
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro i _
        by_cases hi : i.val<w
        · exact (Polynomial.natDegree_smul_le _ _).trans (by
            rw [(horner_poly_monic_degree_0203 coeff i.val).2]
            omega)
        · rw [hPadZero i.val (by omega) j,zero_smul,Polynomial.natDegree_zero]
          omega
      omega
  have hBasis := actual_horner_basis_independent_0203 coeff (sl ∘ Sum.inl)
    (hs.comp Sum.inl_injective)
  funext ij
  let g : Fin p→ℂ := fun i=>X₀ i.val ij.2
  have hzero : (∑ i : Fin p,g i •
       (fun h : Fin p=>basicHorner0203 coeff p i (sl (.inl h))))=0 := by
    funext b
    have hh := congrArg (fun f : ℂ[X]=>f.eval (sl (.inl b))) (congrFun hF ij.2)
    simp only [F,Pi.zero_apply,Polynomial.eval_zero,Polynomial.eval_finsetSum,
      Polynomial.eval_smul,horner_poly_eval_0203] at hh
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,g,basicHorner0203,
      Fin.isLt,if_true]
    exact hh
  have hLI' : LinearIndependent ℂ (fun i : Fin p=>
       (fun h : Fin p=>basicHorner0203 coeff p i (sl (.inl h)))) := by
    exact Eq.mp (congrArg (fun N : ℕ => LinearIndependent ℂ (fun i : Fin N=>
      fun h : Fin p=>basicHorner0203 coeff N i (sl (.inl h)))) (Fintype.card_fin p)) hBasis
  have hAll := (Fintype.linearIndependent_iff.mp hLI') g hzero
  let ip : Fin p := ⟨ij.1.val,ij.1.isLt.trans_le hK⟩
  have hh := hAll ip
  simpa [g,ip,X₀,longAxisPad1442,ij.1.isLt] using hh


/-- The ordinary and divided literal rows span the actual quotient
coordinate rectangle, not just an abstract ideal-check matrix. -/
theorem x2_long_aligned_full_span1442
    {p e l q w m : ℕ} (hl : 0<l) (hq : 0<q) (hw : 0<w) (hwq : w≤q)
    (hP : p+e=q*l) (hK : w+m*q≤p) :
    let K := w+m*q
    ∃ A : LiteralDonor0134 ℂ (Fin p) (Fin e) (Fin K) (Fin l),
      ∃ W : Fin m→Fin p→ℂ,
      Function.Injective A.slope ∧ (∀ h,A.slope h≠0) ∧
      LinearIndependent ℂ W ∧ (∀ a,∑ j,W a j=0) ∧
      Submodule.span ℂ (Set.range (ordinary0134 A)) ⊔
        Submodule.span ℂ (Set.range (fun ah : Fin m×(Fin p⊕Fin e)=>
          primaryDifference0134 A ah.2 (W ah.1))) = ⊤ := by
  classical
  intro K
  obtain ⟨A,W,hS,hNZ,hLI,hMass,hAll⟩ := x2_long_aligned_full_literal1442 hl hq hw hwq hP hK
  refine ⟨A,W,hS,hNZ,hLI,hMass,?_⟩
  let S := Submodule.span ℂ (Set.range (ordinary0134 A)) ⊔
        Submodule.span ℂ (Set.range (fun ah : Fin m×(Fin p⊕Fin e)=>
          primaryDifference0134 A ah.2 (W ah.1)))
  change S=⊤
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro φ hφ
  change φ=0
  have hVan := (Submodule.mem_dualAnnihilator φ).mp hφ
  let X : Fin K×Fin l→ℂ := fun ij=>φ (Pi.single ij 1)
  have hΦ (v : Fin K×Fin l→ℂ) : longPair1442 X v = φ v := by
    have hv : (∑ ij : Fin K×Fin l,v ij • Pi.single ij (1:ℂ))=v := by
      funext ij
      simp [Pi.single_apply]
    change (∑ ij : Fin K×Fin l,X ij*v ij)=φ v
    calc
      _ = ∑ ij : Fin K×Fin l,φ (v ij • Pi.single ij (1:ℂ)) := by
        apply Finset.sum_congr rfl
        intro ij _
        simp [X,mul_comm]
      _ = φ (∑ ij : Fin K×Fin l,v ij • Pi.single ij (1:ℂ)) := (map_sum _ _ _).symm
      _ = φ v := congrArg φ hv
  have hz := hAll X (fun h=>by
    rw [hΦ]
    exact hVan _ ((le_sup_left : Submodule.span ℂ (Set.range (ordinary0134 A))≤S)
      (Submodule.subset_span ⟨h,rfl⟩))) (fun a h=>by
    rw [hΦ]
    exact hVan _ ((le_sup_right : Submodule.span ℂ (Set.range (fun ah : Fin m×(Fin p⊕Fin e)=>
      primaryDifference0134 A ah.2 (W ah.1)))≤S) (Submodule.subset_span ⟨(a,h),rfl⟩)))
  apply LinearMap.ext
  intro v
  rw [← hΦ,hz]
  simp [longPair1442]

#print axioms x2_long_aligned_full_literal1442
#print axioms x2_long_aligned_full_span1442
end RectangularH3.X2
