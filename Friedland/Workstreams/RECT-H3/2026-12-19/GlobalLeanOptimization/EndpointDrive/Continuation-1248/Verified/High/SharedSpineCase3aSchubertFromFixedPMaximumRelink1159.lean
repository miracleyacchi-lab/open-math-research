import SharedSpineCase3aFixedPAtOriginalMaximumRelink1159
import SharedSpineCase3aSchubertAtLiteralSupportRelink1159
import SharedSpineActualOriginalNormalMvChart

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap MvPolynomial

set_option maxHeartbeats 2400000 in
/-- The literal fixed-P choice with the maximum-normal minor included yields
the numerical Schubert estimate for the physical support stratum. -/
theorem actual_case3a_schubert_from_fixedP_maximum
    [IsAlgClosed ℂ] {a b c : ℕ} (hs : Strict a b c) (ha : 7 ≤ a)
    (hF : L a b + 10 ≤ deficit a b c) (hHalf : 2*(deficit a b c-b) ≤ b)
    {q I : Type} [Fintype q] [Fintype I] {μ w pN sN Bn H : ℕ}
    (pa : Fin a) (pb : Fin b) :
    let r := expected a b c
    let Z := ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ⊕ (Fin r × Fin c)
    let X (i : Fin r) (j : Fin a) : MvPolynomial Z ℂ := MvPolynomial.X (.inl (.inl (i,j)))
    let Y (i : Fin r) (j : Fin b) : MvPolynomial Z ℂ := MvPolynomial.X (.inl (.inr (i,j)))
    let Z₃ (i : Fin r) (j : Fin c) : MvPolynomial Z ℂ := MvPolynomial.X (.inr (i,j))
    let U := rawPairZeroChart pa pb
    let f := deficit a b c-L a b
    let d := f+(a-2)
    let k := halfK b d (a-2) f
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
      (_hEH : deficit a b c = pN+H) (_hps : pN=w+sN)
      (_hB : sN+Bn+L a b=deficit a b c) (_hWL : w ≤ L a b),
      k * (L a b-w) * sN ≤ pN*H := by
  classical
  dsimp only
  intro bU P G₀ hG₀ Nmax hNmax hMaxAt hMax hGood keep outRows hLocal hUpper hOut hEH hps hB hWL
  let r := expected a b c
  let Z := ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ⊕ (Fin r × Fin c)
  let X (i : Fin r) (j : Fin a) : MvPolynomial Z ℂ := MvPolynomial.X (.inl (.inl (i,j)))
  let Y (i : Fin r) (j : Fin b) : MvPolynomial Z ℂ := MvPolynomial.X (.inl (.inr (i,j)))
  let Z₃ (i : Fin r) (j : Fin c) : MvPolynomial Z ℂ := MvPolynomial.X (.inr (i,j))
  let E := deficit a b c
  let f := E-L a b
  let d := f+(a-2)
  let k := halfK b d (a-2) f
  have hab := hs.ordered₁
  have ha₀ := hs.first
  have hL : L a b=(a-1)+(b-1) := by unfold L; omega
  have hd : d=E-b := by dsimp only [d,f,E]; omega
  obtain ⟨_,hk,_⟩ := halfK_label_roster (b := b) (f := f) (n := a-2) (by omega) (by
    change 2*d ≤ b
    rwa [hd])
  change k ≤ b at hk
  let eR : Fin E ≃ ReserveY (b-k) k ⊕ Fin d := Fintype.equivOfCardEq (by
    simp only [ReserveY,Fintype.card_sum,Fintype.card_fin]
    dsimp only [d,f,E]
    omega)
  let eF : Fin sN ⊕ Fin Bn ≃ Fin f := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_fin]
    dsimp only [f,E]
    omega)
  let ei := (Equiv.refl (Fin k)).prodCongr (eR.prodCongr eF)
  change k*(L a b-w)*sN ≤ pN*H
  have hSch := actual_case3a_schubert_at_literal_support (c := c) (r := r) (k := k) (m := 0) (j := L a b-w)
    (fun _ => pa) (fun _ => pb) (fun _ => bU) hEH hps hB (by omega)
  simp only [zero_add] at hSch
  apply hSch
  intro Q hQ
  have hQ' : rename ei Q ≠ 0 := by
    intro h
    exact hQ (rename_injective ei ei.injective (by simpa only [map_zero] using h))
  obtain ⟨v,u,_,marks,er,ec,C,A,hG,hRank,hNZ,hRadial,hpair,_,hw,hA,hQv,_⟩ :=
    actual_case3a_fixedP_at_original_normal_maximum hs ha hF hHalf pa pb bU P G₀ hG₀ Nmax hNmax
      hMaxAt hMax hGood keep outRows hLocal hUpper hOut (rename ei Q) hQ'
  let x i j := eval v (X i j)
  let y i j := eval v (Y i j)
  let z i j := eval v (Z₃ i j)
  let N := P.map (eval v) *ᵥ u
  have hN : originalNormalMatrix x y z *ᵥ N = 0 := by
    rw [← originalNormalMvMatrix_eval X Y Z₃ v]
    exact (hGood v hG).2.1 u
  have hdim := Submodule.finrank_quotient_add_finrank (radialSpan x y)
  have hX : finrank ℂ (Pair a b) = a*b := by simp [Pair,Module.finrank_pi_fintype,Finset.sum_const]
  rw [hX,hRadial] at hdim
  have hE' : finrank ℂ (Pair a b ⧸ radialSpan x y) = E := by
    change _ = a*b-r
    omega
  let A' i := (A i).submatrix (ec i).symm eF
  let C' := C.submatrix eR _root_.id
  refine ⟨x,y,z,N,marks,A',C',hNZ,hN,hRank,hE',?_,hw,?_,?_⟩
  · simpa only [hL] using hpair
  · intro i
    ext n
    change (∃ z', A' i *ᵥ z' = n) ↔ rawPairNormalConstraint x y (marks i) *ᵥ n = 0
    have hm (z' : Fin sN ⊕ Fin Bn → ℂ) :
        A' i *ᵥ z' = ((A i) *ᵥ (z' ∘ eF.symm)) ∘ (ec i).symm :=
      Matrix.submatrix_mulVec_equiv _ _ _ _
    have hn :
        (rawPairNormalConstraint x y (marks i) *ᵥ n = 0) ↔
        ((rawPairNormalConstraint x y (marks i)).submatrix (er i) (ec i) *ᵥ
          (n ∘ ec i) = 0) := by
      rw [Matrix.submatrix_mulVec_equiv]
      simp only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
      constructor
      · intro he
        rw [he]
        rfl
      · intro he
        exact (er i).surjective.injective_comp_right (by simpa using he)
    rw [hn]
    change _ ↔ n ∘ ec i ∈ LinearMap.ker ((rawPairNormalConstraint x y (marks i)).submatrix
      (er i) (ec i)).mulVecLin
    rw [← hA i]
    constructor
    · rintro ⟨u',hu'⟩
      refine ⟨u' ∘ eF.symm,?_⟩
      change A i *ᵥ (u' ∘ eF.symm) = n ∘ ec i
      rw [hm] at hu'
      exact funext (fun t => by simpa using congrFun hu' (ec i t))
    · rintro ⟨u',hu'⟩
      change A i *ᵥ u' = n ∘ ec i at hu'
      refine ⟨u' ∘ eF,?_⟩
      rw [hm]
      simp only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,
        hu']
  · rw [eval_rename] at hQv
    have he : (fun t : Fin k × Fin E × (Fin sN ⊕ Fin Bn) => (C' * A' t.1) t.2.1 t.2.2) =
        (fun t => (C.submatrix _root_.id (ec t.1) * A t.1) t.2.1 t.2.2) ∘ ei := by
      funext t
      have hM : C' * A' t.1 =
          (C.submatrix _root_.id (ec t.1) * A t.1).submatrix eR eF := by
        symm
        exact (Matrix.submatrix_mul_equiv (C.submatrix _root_.id (ec t.1)) (A t.1)
          eR (ec t.1).symm eF).symm.trans (by simp [Matrix.submatrix_submatrix,C',A'])
      exact congrFun (congrFun hM t.2.1) t.2.2
    rwa [he]

#print axioms actual_case3a_schubert_from_fixedP_maximum
end RectangularH3.SharedSpine.Literal
