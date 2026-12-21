import SharedSpineActualAllPairRankGuard
import Mathlib.Logic.Equiv.Fin.Basic

namespace RectangularH3.LowDeficit
open RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal
open Matrix Module MvPolynomial
noncomputable section

/-- A marked coordinate pair and r-1 independent radials outside both
its row and its column. The chosen physical two-arm/radial minor is
literally an identity, independent of the active critical E budget. -/
private theorem higher_one_mark_physical_minor1031 {a b r : ℕ}
    (ha : 0<a) (hb : 0<b) (hr : 0<r) (room : r-1 ≤ (a-1)*(b-1)) :
    ∃ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (s : Fin r)
      (pr : Fin (r+(a-1)+(b-1)) → MarkPairArm a b r)
      (pc : Fin (r+(a-1)+(b-1)) → Fin a × Fin b),
      ((rawPairNormalConstraint x y s).submatrix pr pc).det ≠ 0 := by
  classical
  let A := Fin (a-1)
  let B := Fin (b-1)
  let R := Fin (r-1)
  let ea : Option A ≃ Fin a := (finSuccEquiv (a-1)).symm.trans (finCongr (by omega))
  let eb : Option B ≃ Fin b := (finSuccEquiv (b-1)).symm.trans (finCongr (by omega))
  let er : Option R ≃ Fin r := (finSuccEquiv (r-1)).symm.trans (finCongr (by omega))
  have hc : Fintype.card R ≤ Fintype.card (A × B) := by simpa [R,A,B] using room
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hc
  let pos : Option R → Option A × Option B :=
    fun p => match p with
    | none => (none,none)
    | some i => (some (ρ i).1,some (ρ i).2)
  have hpos : Function.Injective pos := by
    intro u v h
    cases u with
    | none => cases v <;> simp_all [pos]
    | some i =>
      cases v with
      | none => simp [pos] at h
      | some j =>
        have h1 := Option.some.inj (congrArg Prod.fst h)
        have h2 := Option.some.inj (congrArg Prod.snd h)
        exact congrArg Option.some (ρ.injective (Prod.ext h1 h2))
  let S := Option R ⊕ (A ⊕ B)
  let dst : S → Option A × Option B :=
    Sum.elim pos (Sum.elim (fun i => (some i,none)) (fun j => (none,some j)))
  have hdst : Function.Injective dst := by
    intro u v h
    rcases u with (i|(i|i)) <;> rcases v with (j|(j|j))
    · exact congrArg Sum.inl (hpos h)
    · cases i <;> simp [dst,pos] at h
    · cases i <;> simp [dst,pos] at h
    · cases j <;> simp [dst,pos] at h
    · have h' : i=j := by simpa [dst] using h
      subst j
      rfl
    · simp [dst] at h
    · cases j <;> simp [dst,pos] at h
    · simp [dst] at h
    · have h' : i=j := by simpa [dst] using h
      subst j
      rfl
  let col (t : S) : Fin a × Fin b := (ea (dst t).1,eb (dst t).2)
  have hcol : Function.Injective col := by
    intro u v h
    apply hdst
    exact Prod.ext (ea.injective (congrArg Prod.fst h)) (eb.injective (congrArg Prod.snd h))
  let row : S → MarkPairArm a b r :=
    Sum.elim (fun i => .inl (er i)) (Sum.elim
      (fun i => .inr (.inl (ea (some i)))) (fun j => .inr (.inr (eb (some j)))))
  let x (i : Fin r) : Fin a → ℂ := Pi.single (col (.inl (er.symm i))).1 1
  let y (i : Fin r) : Fin b → ℂ := Pi.single (col (.inl (er.symm i))).2 1
  let s : Fin r := er none
  have hx : x s = Pi.single (ea none) 1 := by simp [x,s,col,dst,pos]
  have hy : y s = Pi.single (eb none) 1 := by simp [y,s,col,dst,pos]
  have hEntry (i j : S) : (rawPairNormalConstraint x y s) (row i) (col j) =
      (Pi.single (col i).1 (1:ℂ) : Fin a → ℂ) (col j).1 *
      (Pi.single (col i).2 (1:ℂ) : Fin b → ℂ) (col j).2 := by
    rcases i with (i|(i|i))
    · simp [row,rawPairNormalConstraint,x,y]
    · change (if (col j).1 = ea (some i) then y s (col j).2 else 0) = _
      rw [hy]
      change _ = (Pi.single (ea (some i)) (1:ℂ) : Fin a → ℂ) (col j).1 *
        (Pi.single (eb none) (1:ℂ) : Fin b → ℂ) (col j).2
      simp [Pi.single_apply]
      by_cases h : (col j).1 = ea (some i) <;> simp [h]
    · change (if (col j).2 = eb (some i) then x s (col j).1 else 0) = _
      rw [hx]
      change _ = (Pi.single (ea none) (1:ℂ) : Fin a → ℂ) (col j).1 *
        (Pi.single (eb (some i)) (1:ℂ) : Fin b → ℂ) (col j).2
      simp [Pi.single_apply,mul_ite]
  have hid : (rawPairNormalConstraint x y s).submatrix row col = (1 : Matrix S S ℂ) := by
    ext i j
    rw [Matrix.submatrix_apply,hEntry]
    by_cases h : j=i
    · subst j
      simp
    · by_cases h1 : (col j).1 = (col i).1
      · have h2 : (col j).2 ≠ (col i).2 := fun e => h (hcol (Prod.ext h1 e))
        rw [Matrix.one_apply_ne (Ne.symm h),Pi.single_eq_of_ne h2,mul_zero]
      · rw [Matrix.one_apply_ne (Ne.symm h),Pi.single_eq_of_ne h1,zero_mul]
  have hS : Fintype.card S = r+(a-1)+(b-1) := by
    simp only [S,R,A,B,Fintype.card_sum,Fintype.card_option,Fintype.card_fin]
    omega
  let e := (Fintype.equivFinOfCardEq hS).symm
  refine ⟨x,y,s,row ∘ e,col ∘ e,?_⟩
  rw [← Matrix.submatrix_submatrix,hid,Matrix.submatrix_one_equiv e,Matrix.det_one]
  exact one_ne_zero

/-- Supplies the true zero-coordinate pair gauges, all projected pair
dimensions, and literal quotient dimension on one original raw open.
No normal or contact flags have been artificially added to the record. -/
theorem higher_genuine_pair_quotient_guard1031 {Z : Type} {a b r : ℕ}
    (vars : ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ↪ Z)
    (ha : 0<a) (hb : 0<b) (hr : 0<r) (room : r-1 ≤ (a-1)*(b-1))
    (pa : Fin a) (pb : Fin b) :
    let X v (i : Fin r) (u : Fin a) := v (vars (.inl (i,u)))
    let Y v (i : Fin r) (u : Fin b) := v (vars (.inr (i,u)))
    ∃ G : MvPolynomial Z ℂ, G ≠ 0 ∧ ∀ v : Z → ℂ, eval v G ≠ 0 →
      (∀ i, X v i pa ≠ 0 ∧ Y v i pb ≠ 0) ∧
      finrank ℂ (Pair a b ⧸ radialSpan (X v) (Y v)) = a*b-r ∧
      ∀ i, finrank ℂ (LinearMap.range
        ((((radialSpan (X v) (Y v)).mkQ).comp (pairDLinear (X v i) (Y v i))).comp
          (rawPairZeroChart pa pb).subtype)) = (a-1)+(b-1) := by
  dsimp only
  obtain ⟨x,y,s,pr,pc,hm⟩ := higher_one_mark_physical_minor1031 ha hb hr room
  obtain ⟨G,hG,hgood⟩ := actual_all_pair_dimensions_guard vars s pa pb x y pr pc hm
  refine ⟨G,hG,fun v hv => ?_⟩
  obtain ⟨hn,hrank,hpair⟩ := hgood v hv
  refine ⟨hn,?_,hpair⟩
  let R := radialSpan (fun i j => v (vars (.inl (i,j)))) (fun i j => v (vars (.inr (i,j))))
  have hdim := R.finrank_quotient_add_finrank
  have hfull : finrank ℂ (Pair a b) = a*b := by
    change finrank ℂ (Fin a → Fin b → ℂ) = a*b
    rw [Module.finrank_pi_fintype]
    simp
  change finrank ℂ R = r at hrank
  rw [hrank,hfull] at hdim
  change finrank ℂ (Pair a b ⧸ R) = a*b-r
  omega

#print axioms higher_one_mark_physical_minor1031
#print axioms higher_genuine_pair_quotient_guard1031
end
end RectangularH3.LowDeficit
