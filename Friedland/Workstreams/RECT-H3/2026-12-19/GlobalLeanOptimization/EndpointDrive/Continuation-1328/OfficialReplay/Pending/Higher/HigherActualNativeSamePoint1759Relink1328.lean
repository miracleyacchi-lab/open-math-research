import HigherActualRawGSPacket1732Relink1328
import SharedSpineActualSelectedCase3aPoint
import SharedSpineActualCommonRadicalGuard
import SharedSpineActualRadicalCommonDimension
import PlateauEndpoint

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap MvPolynomial RectangularH3.LowDeficit

set_option maxHeartbeats 1800000 in
/- The HIGHER literal packet is consumed at the original xyz maximum-normal
point, together with the same local and outside minors and radical guard.
The half-width Case 3a roster and its arithmetic are not used. -/
theorem higher_actual_native_same_point1759
    {a b c : ℕ} (hs : Strict a b c)
    {q I : Type} [Fintype q] [Fintype I] {μ w pN k : ℕ}
    (pa : Fin a) (pb : Fin b) :
    let r := expected a b c
    let Z := ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ⊕ (Fin r × Fin c)
    let X (i : Fin r) (j : Fin a) : MvPolynomial Z ℂ := MvPolynomial.X (.inl (.inl (i,j)))
    let Y (i : Fin r) (j : Fin b) : MvPolynomial Z ℂ := MvPolynomial.X (.inl (.inr (i,j)))
    let Z₃ (i : Fin r) (j : Fin c) : MvPolynomial Z ℂ := MvPolynomial.X (.inr (i,j))
    let U := rawPairZeroChart pa pb
    let f := deficit a b c-L a b
    let p := r+(a-1)+(b-1)
    ∀ (bU : Basis I ℂ U)
      (P : Matrix (RawIndex a b c) q (MvPolynomial Z ℂ))
      (G₀ : MvPolynomial Z ℂ) (_hG₀ : G₀ ≠ 0)
      (Nmax : MvPolynomial (Z ⊕ q) ℂ) (_hNmax : Nmax ≠ 0)
      (_hMaxAt : ∀ (v : Z → ℂ) (u : q → ℂ), eval v G₀ ≠ 0 → eval (Sum.elim v u) Nmax ≠ 0 →
        finrank ℂ (LinearMap.range (rawNormal (P.map (eval v) *ᵥ u))) = pN)
      (_hMax : ∀ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ),
        (originalNormalMatrix x y z).rank ≤ μ)
      (_hGood : ∀ v : Z → ℂ, eval v G₀ ≠ 0 →
        ((originalNormalMvMatrix X Y Z₃).map (eval v)).rank = μ ∧
        (∀ u, (originalNormalMvMatrix X Y Z₃).map (eval v) *ᵥ (P.map (eval v) *ᵥ u) = 0) ∧
        ∀ N, (originalNormalMvMatrix X Y Z₃).map (eval v) *ᵥ N = 0 →
          ∃ u, P.map (eval v) *ᵥ u = N)
      (keep : Fin w ↪ Fin r)
      (outRows : {i : Fin r // i ∉ Set.range keep} → Fin w → Vel a b)
      (_hLocal : ∀ i : Fin r, ∃ (v : Z → ℂ) (u : q → ℂ),
        (actual_static_support_restriction (P.map (eval v) *ᵥ u)
          (fun j => eval v (X i j)) (fun j => eval v (Y i j)) (fun j => (bU j).val)).rank = w)
      (_hUpper : ∀ (v : Z → ℂ) (u : q → ℂ) i, eval v G₀ ≠ 0 → eval (Sum.elim v u) Nmax ≠ 0 →
        (actual_static_support_restriction (P.map (eval v) *ᵥ u)
          (fun j => eval v (X i j)) (fun j => eval v (Y i j)) (fun j => (bU j).val)).rank ≤ w)
      (_hOut : ∀ i : {i : Fin r // i ∉ Set.range keep}, ∃ (v : Z → ℂ) (u : q → ℂ),
        Matrix.det (Matrix.of (fun h j : Fin w =>
          rawNormal (P.map (eval v) *ᵥ u) (fun l => eval v (Z₃ (keep j) l))
            (pairD (fun l => eval v (X i.val l)) (outRows i h).1
              (fun l => eval v (Y i.val l)) (outRows i h).2))) ≠ 0)
      (Q : MvPolynomial (Fin k × Fin (deficit a b c) × Fin f) ℂ),
      @HigherActualRawGS1732 Z a b r k (deficit a b c) f pa pb ⟨Sum.inl,Sum.inl_injective⟩ Q →
    ∃ (v : Z → ℂ) (u : q → ℂ) (m : ℕ) (s : Fin k ↪ Fin r)
      (er : Fin k → Fin p ⊕ Fin 2 ≃ MarkPairArm a b r)
      (ec : Fin k → Fin p ⊕ Fin f ≃ Fin a × Fin b)
      (C : Matrix (Fin (deficit a b c)) (Fin a × Fin b) ℂ)
      (A : Fin k → Matrix (Fin p ⊕ Fin f) (Fin f) ℂ),
      let x (i : Fin r) (j : Fin a) := eval v (X i j)
      let y (i : Fin r) (j : Fin b) := eval v (Y i j)
      let z (i : Fin r) (j : Fin c) := eval v (Z₃ i j)
      let N := P.map (eval v) *ᵥ u
      eval v G₀ ≠ 0 ∧
      finrank ℂ (LinearMap.range (rawNormal N)) = pN ∧
      (∀ i, x i pa ≠ 0 ∧ y i pb ≠ 0) ∧
      finrank ℂ (radialSpan x y) = r ∧
      (∀ i, finrank ℂ (LinearMap.range (((radialSpan x y).mkQ.comp
        (pairDLinear (x i) (y i))).comp U.subtype)) = (a-1)+(b-1)) ∧
      (∀ i, finrank ℂ ((actualRawJ (x i) (y i) (z i) (rawNormal N) U).map
        (((radialSpan x y).mkQ.comp (pairDLinear (x i) (y i))).comp U.subtype)) = m) ∧
      (∀ i, (actual_static_support_restriction N (x i) (y i) (fun j => (bU j).val)).rank = w) ∧
      (∀ i, LinearMap.range (A i).mulVecLin =
        LinearMap.ker ((rawPairNormalConstraint x y (s i)).submatrix (er i) (ec i)).mulVecLin) ∧
      eval (fun t => (C.submatrix _root_.id (ec t.1) * A t.1) t.2.1 t.2.2) Q ≠ 0 ∧
      ∀ i : {i : Fin r // i ∉ Set.range keep}, Matrix.det (Matrix.of (fun h j : Fin w =>
        rawNormal N (z (keep j)) (pairD (x i.val) (outRows i h).1
          (y i.val) (outRows i h).2))) ≠ 0 := by
  classical
  dsimp only
  intro bU P G₀ hG₀ Nmax hNmax hMaxAt hMax hGood keep outRows hLocal hUpper hOut Q Pkt
  let r := expected a b c
  let Z := ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ⊕ (Fin r × Fin c)
  let vars : ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ↪ Z := ⟨Sum.inl,Sum.inl_injective⟩
  let X (i : Fin r) (j : Fin a) : MvPolynomial Z ℂ := MvPolynomial.X (.inl (.inl (i,j)))
  let Y (i : Fin r) (j : Fin b) : MvPolynomial Z ℂ := MvPolynomial.X (.inl (.inr (i,j)))
  let Z₃ (i : Fin r) (j : Fin c) : MvPolynomial Z ℂ := MvPolynomial.X (.inr (i,j))
  have cover (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) :
      ∃ v : Z → ℂ, (fun i j => eval v (X i j)) = x ∧
        (fun i j => eval v (Y i j)) = y ∧ (fun i j => eval v (Z₃ i j)) = z := by
    refine ⟨Sum.elim (Sum.elim (fun p => x p.1 p.2) (fun p => y p.1 p.2))
      (fun p => z p.1 p.2), ?_, ?_, ?_⟩ <;> (funext i j; exact MvPolynomial.eval_X _)
  obtain ⟨s,coords,er,ec,GS,hGS,hRead⟩ := Pkt
  have hRpos : 0 < r := (expected_pos_lt_product hs).1
  let s₀ : Fin r := ⟨0,hRpos⟩
  obtain ⟨κ,GK,hGK,hBorder⟩ := actual_case3a_common_radical_guard X Y Z₃ cover
    (rawPairZeroChart pa pb) bU s₀ P G₀ hG₀ hMax hGood
  let lift (G : MvPolynomial Z ℂ) := MvPolynomial.rename (Sum.inl : Z → Z ⊕ q) G
  have hLift (G : MvPolynomial Z ℂ) (h : G ≠ 0) : lift G ≠ 0 := by
    intro hh
    apply h
    apply MvPolynomial.rename_injective (Sum.inl : Z → Z ⊕ q) Sum.inl_injective
    simpa only [map_zero] using hh
  obtain ⟨v,u,hV,⟨A,hA,hQA⟩,hPiv,hOutside⟩ := actual_selected_case3a_schubert_point
    X Y Z₃ P (fun j => (bU j).val) keep outRows
    (lift G₀ * (lift GS * GK) * Nmax)
    (mul_ne_zero (mul_ne_zero (hLift _ hG₀) (mul_ne_zero (hLift _ hGS) hGK)) hNmax)
    s er ec coords Q GS hGS
    (by
      intro w hW
      have hf := (hRead w hW).2.2.2
      simpa only [X,Y,vars,r,MvPolynomial.eval_X,Function.Embedding.coeFn_mk] using hf) hLocal hOut
  have hV' : (eval v G₀ * (eval v GS * eval (Sum.elim v u) GK)) *
      eval (Sum.elim v u) Nmax ≠ 0 := by
    simpa only [map_mul,lift,actual_free_normal_lift_raw_eval] using hV
  have hMaxN := right_ne_zero_of_mul hV'
  have hV' := left_ne_zero_of_mul hV' 
  have h0 := left_ne_zero_of_mul hV'
  have hD := left_ne_zero_of_mul (right_ne_zero_of_mul hV')
  have hK' := right_ne_zero_of_mul (right_ne_zero_of_mul hV')
  obtain ⟨hnz,hr,hpd,_⟩ := hRead v hD
  have hw i : (actual_static_support_restriction (P.map (eval v) *ᵥ u)
      (fun j => eval v (X i j)) (fun j => eval v (Y i j)) (fun j => (bU j).val)).rank = w := by
    obtain ⟨_,_,_,eR,eC,hh⟩ := hPiv i
    have hl := Matrix.rank_submatrix_le (actual_static_support_restriction (P.map (eval v) *ᵥ u)
      (fun j => eval v (X i j)) (fun j => eval v (Y i j)) (fun j => (bU j).val))
      (fun j => eR (.inl j)) (fun j => eC (.inl j))
    rw [Matrix.rank_of_det_ne_zero hh,Fintype.card_fin] at hl
    exact le_antisymm (hUpper v u i h0 hMaxN) hl
  let vx := fun i j => eval v (X i j)
  let vy := fun i j => eval v (Y i j)
  let vz := fun i j => eval v (Z₃ i j)
  have ex : vx = fun i j => v (vars (.inl (i,j))) := by
    funext i j
    exact MvPolynomial.eval_X _
  have ey : vy = fun i j => v (vars (.inr (i,j))) := by
    funext i j
    exact MvPolynomial.eval_X _
  have hRank : finrank ℂ (radialSpan vx vy) = r := by rw [ex,ey]; exact hr
  have hPair (i : Fin r) : finrank ℂ (LinearMap.range (((radialSpan vx vy).mkQ.comp
        (pairDLinear (vx i) (vy i))).comp (rawPairZeroChart pa pb).subtype)) = (a-1)+(b-1) := by
    rw [ex,ey]
    exact hpd i
  let fpa := (LinearMap.proj pa).comp (LinearMap.fst ℂ (Fin a → ℂ) (Fin b → ℂ))
  let fpb := (LinearMap.proj pb).comp (LinearMap.snd ℂ (Fin a → ℂ) (Fin b → ℂ))
  let fp := fpa.prod fpb
  have ho : Function.Surjective fp := by
    rintro ⟨x,y⟩
    refine ⟨(Pi.single pa x, Pi.single pb y), Prod.ext ?_ ?_⟩
    · change (Pi.single pa x : Fin a → ℂ) pa = x
      simp
    · change (Pi.single pb y : Fin b → ℂ) pb = y
      simp
  have hkU : LinearMap.ker fp = rawPairZeroChart pa pb := by
    ext z
    change fp z = 0 ↔ fpa z = 0 ∧ fpb z = 0
    exact Prod.mk_eq_zero
  have hU := LinearMap.finrank_range_add_finrank_ker fp
  rw [LinearMap.range_eq_top.mpr ho,finrank_top,Module.finrank_prod,hkU,
    Module.finrank_prod] at hU
  simp only [Module.finrank_self,Module.finrank_pi,Fintype.card_fin] at hU
  change 1 + 1 + finrank ℂ (rawPairZeroChart pa pb) = a + b at hU
  have hab : a ≤ b := hs.ordered₁
  have ha := hs.first
  have hU' : finrank ℂ (rawPairZeroChart pa pb) = (a-1)+(b-1) := by omega
  obtain ⟨m,hm⟩ := actual_case3a_radical_common_dimension vx vy vz (P.map (eval v) *ᵥ u)
    pa pb bU s₀ hU' hPair hw (hBorder v u h0 hK')
  refine ⟨v,u,m,s,er,ec,coords,A,h0,hMaxAt v u h0 hMaxN,?_,hRank,hPair,hm,hw,hA,hQA,hOutside⟩
  intro i
  change vx i pa ≠ 0 ∧ vy i pb ≠ 0
  rw [ex,ey]
  exact hnz i

#print axioms higher_actual_native_same_point1759
end RectangularH3.SharedSpine.Literal
