import SharedSpineActualScalarQRawReferenceRelink1159
import SharedSpineScalarOldColumnsSplitRelink1159
import SharedSpineNormalAffineGenuineSchubertSeparatedRelink1159
import SharedSpineOriginalEq3DirectInputRelink1159
import SharedSpineShiftBlockFirstRestricted
import SharedSpineActualFirstQEntireRelink1159
import SharedSpineFirstScalarCoreRosterShear
import SharedSpineScalarAppendEigen
import SharedSpineActualScalarRosterCard

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap TensorProduct MvPolynomial
open scoped TensorProduct

set_option maxHeartbeats 1400000 in
theorem actual_fixedP_Q_raw_from_original_shift_counted
    {a b r b₀ k f d : ℕ} {D G Z : Type} [IsAlgClosed ℂ]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype G] [DecidableEq G]
    [Nonempty G] [Fintype Z] [DecidableEq Z]
    (hfd : f ≤ d) (batch : Fin k → Option G)
    (hd : Fintype.card D = d)
    (hres : ∀ j, k + Fintype.card {i : Fin k // batch i = batch j} * f ≤ b₀ + k)
    (hOutWidth : ∀ (j : Fin k) (g : Option G), g ≠ batch j →
      d + Fintype.card {i : Fin k // batch i = g} * f ≤ b₀)
    (hg : ∀ g : G, Nonempty (ActualBatchLabels batch (some g)))
    (hWidth : ∀ g : G, d * Fintype.card (ActualBatchLabels batch (some g)) ≤ b₀)
    (sel : FirstAffineRows batch none d ↪ Fin b₀)
    (n : D → ℕ) (e : (Fin b₀ → ℂ) ≃ₗ[ℂ] BatchCoreInput ℂ n)
    (hlen : ∀ g, Fintype.card (ActualBatchLabels batch none) ≤ n g+1)
    (eA : (Option (Bool ⊕ (G ⊕ Z)) → ℂ) ≃ₗ[ℂ] (Fin a → ℂ))
    (eB : ((Fin b₀ → ℂ) × (Fin k → ℂ)) ≃ₗ[ℂ] (Fin b → ℂ))
    (hSplit : ∀ l : Bool ⊕ (G ⊕ Z), Fintype.card {j // j ≠ l} = d-f)
    (hRank : r + (b+d) = a*b)
    (Q : MvPolynomial (Fin k × (ReserveY b₀ k ⊕ D) × Fin f) ℂ) (hQ : Q ≠ 0) :
    ∃ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (mark : Fin k ↪ Fin r)
      (C : Matrix (ReserveY b₀ k ⊕ D) (Fin a × Fin b) ℂ)
      (Frame : Fin k → Matrix (Fin a × Fin b) (Fin f) ℂ),
      (∀ i, Function.Injective (Frame i).mulVec) ∧
      (∀ i, LinearMap.range (Frame i).mulVecLin =
        LinearMap.ker (rawPairNormalConstraint x y (mark i)).mulVecLin) ∧
      eval (fun t => (C * Frame t.1) t.2.1 t.2.2) Q ≠ 0 := by
  classical
  let V := Fin b₀ → ℂ
  let ed : Fin d ≃ D := (Fintype.equivFinOfCardEq hd).symm
  let firstIndex := Fintype.equivFin (ActualBatchLabels batch none)
  let lam₀ (i : ActualBatchLabels batch none) : ℂ := (firstIndex i).val
  let J (q : Fin k × Option G) : Prop := q.2 ≠ batch q.1
  let I := {q : Fin k × Option G // J q}
  let ξ (g : D) (i : Fin (n g+1)) : ℂ := i.val
  let η := ξ
  have hξ (g : D) (j : Fin (n g)) : ξ g j.succ ≠ ξ g j.castSucc :=
    fun h => by
      have hh : j.succ.val = j.castSucc.val := Nat.cast_injective h
      simp at hh
  have hη (g : D) (j : Fin (n g)) : η g j.castSucc ≠ η g j.succ := (hξ g j).symm
  let Fbase := shiftBlockFixedFirstRows n e ξ η
  let p (t : FirstAffineRows batch none d) := fixedFirstLiteralFrame n e (lam₀ t.1) (ed t.2)
  let r₀ (t : FirstAffineRows batch none d) := (p t).comp (LinearMap.inl ℂ V (D → ℂ))
  let θ₀ (t : FirstAffineRows batch none d) := (p t).comp (LinearMap.inr ℂ V (D → ℂ))
  have hrl : LinearIndependent ℂ r₀ := by
    let l (i : Fin (Fintype.card (ActualBatchLabels batch none))) : ℂ := i.val
    let E := (Equiv.prodCongr firstIndex ed).trans (Equiv.prodComm _ _)
    exact (fixed_first_literal_restrictions_independent n e l
      (fun _ _ h => Fin.ext (Nat.cast_injective h)) hlen).comp E E.injective
  obtain ⟨E₁,C₁,x,P,A₁,hP,hA₁,hFirst,hN,hQx,hCross,lam₁,hsep₁,hRows⟩ :=
    normalAffine_original_Q_schubert_realized_separated (K := ℂ)
      hfd batch none (fun g : G => some g)
      (fun i : I => i.val.2) (fun i : I => i.val.1)
      (fun i => i.property.symm) (fun i => hOutWidth _ _ i.property)
      hres (fun _ => Option.some_ne_none _) hg hd hWidth
      sel r₀ θ₀ hrl (Fbase false) (shiftBlock_fixed_first_P_onto n e ξ η) Q hQ
  choose Ag hAg using hRows
  choose μ vg hμ heig using fun g => (hAg g).2
  let F₁ := fun i : Bool => firstBatchChangedRow E₁ C₁ (Fbase i)
  let A : G ⊕ Z → V →ₗ[ℂ] V := Sum.elim (fun g => (Ag g).toLin') (fun _ => A₁.toLin')
  let F := Sum.elim F₁ (fun g => (A g).prod P.toLin')
  let row : Option G ↪ Bool ⊕ (G ⊕ Z) :=
    ⟨fun g => g.elim (.inl false) (fun j => .inr (.inl j)), by
      intro g g' h
      cases g <;> cases g' <;> simp_all⟩
  let elev (j : Fin k) (q : Option G) : batch j = q → ℂ := match q with
    | none => fun h => lam₀ ⟨j,h⟩
    | some g => fun h => lam₁ g ⟨j,h⟩
  let eigen (j : Fin k) : ℂ := elev j (batch j) rfl
  have helev {j : Fin k} {q : Option G} (h : batch j = q) : eigen j = elev j q h := by
    cases h
    rfl
  have hsep : ∀ i j, batch j = batch i → j ≠ i → eigen j ≠ eigen i := by
    intro i j hij hne he
    cases h : batch i with
    | none =>
      have h' := hij.trans h
      have he' : lam₀ ⟨j,h'⟩ = lam₀ ⟨i,h⟩ := (helev h').symm.trans (he.trans (helev h))
      exact hne (congrArg Subtype.val (firstIndex.injective (Fin.ext (Nat.cast_injective he'))))
    | some g =>
      have h' := hij.trans h
      have he' : lam₁ g ⟨j,h'⟩ = lam₁ g ⟨i,h⟩ := (helev h').symm.trans (he.trans (helev h))
      exact hne (congrArg Subtype.val (hsep₁ g he'))
  have hH (j : Fin k) (φ : Dual ℂ (V × (D → ℂ))) :
      φ ∈ Submodule.span ℂ (Set.range (affineOldCoreCovector (affineNormalDecodedH x) j)) ↔
        ∀ u, φ (F (row (batch j)) u - eigen j • LinearMap.inl ℂ _ _ u) = 0 := by
    have hann (T : V →ₗ[ℂ] V × (D → ℂ)) :
        φ ∈ (LinearMap.range T).dualAnnihilator ↔ ∀ u, φ (T u) = 0 := by
      rw [Submodule.mem_dualAnnihilator]
      exact ⟨fun h u => h _ ⟨u,rfl⟩,fun h _ ⟨u,hu⟩ => hu ▸ h u⟩
    change φ ∈ Submodule.span ℂ (Set.range (fun l : Fin d =>
      (fixedPCovectorOfRow (fun y => affineNormalDecodedH x j (.inl y) l)).coprod
        (fixedPCovectorOfRow (fun y => affineNormalDecodedH x j (.inr y) l)))) ↔ _
    cases h : batch j with
    | none =>
      have hR := actual_first_Q_columns_entire batch none ⟨j,h⟩ n e ed ξ η lam₀ E₁ C₁ x hFirst
      rw [hR,hann,helev h]
      rfl
    | some g =>
      have hR := (hAg g).1 ⟨j,h⟩
      rw [hR,hann,helev h]
      change (∀ u, φ ((Ag g).toLin' u - lam₁ g ⟨j,h⟩ • u,P.toLin' u) = 0) ↔
        ∀ u, φ (((Ag g).toLin' u,P.toLin' u) - lam₁ g ⟨j,h⟩ • (u,0)) = 0
      simp
  obtain ⟨hSolo,hCross'⟩ := own_restriction_from_original_cross hfd batch x
    (fun j => by cases h : batch j with
      | none => exact ⟨some (Classical.choice ‹Nonempty G›), by simp⟩
      | some g => exact ⟨none,by simp⟩)
    (fun j g h => hCross ⟨(j,g),h⟩)
  let B (g : G ⊕ Z) : Basis (Fin b₀) ℂ V :=
    g.elim vg (fun _ => Pi.basisFun ℂ (Fin b₀))
  let M (g : G ⊕ Z) : Fin b₀ → ℂ := g.elim μ (fun _ => 0)
  have hEigen (g : G ⊕ Z) (i) : (A g-A₁.toLin') (B g i) = M g i • B g i := by
    cases g with
    | inl g =>
      have h := heig g i
      rw [Matrix.sub_mulVec] at h
      exact h
    | inr z => simp [A,B,M]
  have hF₁ (u : V) : F₁ false u = (A₁.toLin' u,P.toLin' u) := by
    rw [hA₁,hP,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
    rfl
  have hξ' := shiftBlock_fixed_first_rows_factored n e ξ η hξ hη
  obtain ⟨hshear,hLS,hKS⟩ := first_scalar_core_roster_shear E₁ C₁ Fbase
    (shiftBlockFirstFactor n ξ η) (fun i => e.symm (shiftBlockSecondFactor n ξ η i))
    hξ'.2.2 hξ'.1 hξ'.2.1
  obtain ⟨xc,yc,hCore,hL,hS⟩ := scalar_append_eigen_factored_roster F₁ A₁.toLin' A P.toLin'
    hF₁ B M hEigen _ _ hshear hLS hKS
  choose split hleft using fun j : Fin k =>
    affine_scalar_old_columns_split hfd (row (batch j)) (hSplit _)
  have hcA : Fintype.card (Option (Bool ⊕ (G ⊕ Z))) = a := by
    simpa only [Module.finrank_fin_fun,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using eA.finrank_eq
  have hcB : b = b₀+k := by
    simpa only [Module.finrank_fin_fun,Module.finrank_prod] using eB.symm.finrank_eq
  obtain ⟨er⟩ := actual_scalar_core_roster_card hcA hcB (by rwa [hd]) F xc yc hCore hL hS
  obtain ⟨x',y',mark,C',Frame,hI,hK,_,hEval⟩ :=
    actual_full_scalar_Q_raw_reference hfd batch row eigen hsep (affineNormalDecodedN x) hN
      (affineNormalDecodedH x) (affineNormalDecodedTail x) F split hleft hSolo hH hCross'
      xc yc hCore hL hS eA eB er Q hQx
  exact ⟨x',y',mark,C',Frame,hI,hK,hEval⟩

#print axioms actual_fixedP_Q_raw_from_original_shift_counted
end RectangularH3.SharedSpine.Literal
