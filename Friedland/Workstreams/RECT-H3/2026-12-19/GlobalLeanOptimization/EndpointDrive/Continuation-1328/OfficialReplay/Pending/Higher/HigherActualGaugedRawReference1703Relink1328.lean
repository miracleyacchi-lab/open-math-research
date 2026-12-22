import HigherActualJoinedRawRoster1703Relink1328
import HigherActualGaugeNormal1703
import HigherRetainedSchubertReach1139
import HigherRawRetainedChartGuard1353

namespace RectangularH3.LowDeficit
open Matrix LinearMap Module MvPolynomial
open RectangularH3.FiveCorePoles.Cotangent RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal

/-- Consumer of the physical t=0 prescription. The polynomial hit on the
single gauged table is transported to the actual raw normal frame of the
same marked pure-product roster. No new reference point is assumed. -/
theorem higher_actual_gauged_raw_reference1703
    {I J K : Type} {k a b E r f : ℕ}
    [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq (Fin k ⊕ I)]
    (ex : Fin k ⊕ I ≃ Fin a) (ey : Fin k ⊕ J ≃ Fin b)
    (G : Fin k ⊕ I → (J → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (C : Fin k ⊕ I → (Fin k → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (hOnto : Function.Surjective (higher_t0_quotient G C))
    (B : Basis K ℂ (LinearMap.ker (higher_t0_quotient G C))) (emb : Fin k ↪ K)
    (hMark : ∀ m, (B (emb m)).val =
      (0,thirdPureRow (Pi.single (.inl m) 1) (Pi.single m 1)))
    (hPure : ∀ t, ∃ (x : Fin k ⊕ I → ℂ) (u : J → ℂ) (y : Fin k → ℂ),
      (B t).val = (thirdPureRow x u,thirdPureRow x y))
    (hDim : r+E = a*b) (hEF : (a-1)+(b-1)+f = E)
    (Q : MvPolynomial (Fin k × Fin E × Fin f) ℂ)
    (P : MvPolynomial (HigherCellAtom (Fin k) I J E) ℂ)
    (hRead : ∀ z : HigherCellAtom (Fin k) I J E → ℂ, eval z P ≠ 0 →
      ∃ N : Fin k → Matrix (Fin E) (Fin f) ℂ,
        eval (fun t => N t.1 t.2.1 t.2.2) Q ≠ 0 ∧
        ∀ i, LinearMap.range (N i).mulVecLin =
          LinearMap.ker (higherRetainedRows (fun x j => z (x,j)) i).mulVecLin)
    (g : Fin k → (J → ℂ) ≃ₗ[ℂ] (J → ℂ))
    (hHit : eval (fun (q,e) => match q with
      | .inl (i,j) => G (.inl i) (g i (Pi.single j 1)) e
      | .inr (.inl (i,j)) => C (.inr i) (Pi.single j 1) e
      | .inr (.inr l) => C (.inl l.val.1) (Pi.single l.val.2 1) e) P ≠ 0) :
    ∃ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (mk : Fin k ↪ Fin r)
      (D : Matrix (Fin E) (Fin a × Fin b) ℂ)
      (Frame : Fin k → Matrix (Fin a × Fin b) (Fin f) ℂ),
      (∀ i, Function.Injective (Frame i).mulVec) ∧
      (∀ i, LinearMap.range (Frame i).mulVecLin =
        LinearMap.ker (rawPairNormalConstraint x y (mk i)).mulVecLin) ∧
      eval (fun t => (D * Frame t.1) t.2.1 t.2.2) Q ≠ 0 := by
  classical
  let Φ := higherActualJoinedRaw1703 ex ey G C
  let A := higherRetainedFromRaw ex ey Φ
  let R := higherActualGaugeRecord1703 A g
  have hR (q : HigherRetainedRecordCells (Fin k) I J) :
      R q = match q with
        | .inl (i,j) => G (.inl i) (g i (Pi.single j 1))
        | .inr (.inl (i,j)) => C (.inr i) (Pi.single j 1)
        | .inr (.inr t) => C (.inl t.val.1) (Pi.single t.val.2 1) := by
    have ha : A = _ := higher_actual_joined_raw_cells1703 ex ey G C
    rcases q with ⟨i,j⟩ | (⟨i,j⟩ | t)
    · funext e
      change (∑ t, A (.inl (i,t)) e * g i (Pi.single j 1) t) = _
      rw [ha]
      exact congrFun (LinearMap.toMatrix'_mulVec (G (.inl i)) (g i (Pi.single j 1))) e
    · exact congrFun ha (.inr (.inl (i,j)))
    · exact congrFun ha (.inr (.inr t))
  have hh : eval (fun t : HigherCellAtom (Fin k) I J E => R t.1 t.2) P ≠ 0 := by
    apply ne_of_eq_of_ne _ hHit
    apply congrArg (fun f => eval f P)
    funext q
    rcases q with ⟨⟨i,j⟩ | (⟨i,j⟩ | l),t⟩ <;> rw [hR]
  obtain ⟨N,hQ,hN⟩ := hRead _ hh
  have hNe (i : Fin k) :
      LinearMap.range (N i).mulVecLin = LinearMap.ker (higherRetainedRows A i).mulVecLin :=
    (hN i).trans (higher_actual_gauge_normal1703 A g i)
  let _ (i : Fin k) : Fintype (HigherIncidentCross (Fin k) i) := Fintype.ofFinite _
  have hCard (i : Fin k) :
      Fintype.card ((J ⊕ I) ⊕ HigherIncidentCross (Fin k) i) ≤ (a-1)+(b-1) := by
    have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
    let out (q : HigherIncidentCross (Fin k) i) : Bool × {j : Fin k // j ≠ i} :=
      if h : q.val.val.1 = i then
        (false, ⟨q.val.val.2, fun he => q.val.property (h.trans he.symm)⟩)
      else (true,⟨q.val.val.1,h⟩)
    let ins (q : Bool × {j : Fin k // j ≠ i}) : HigherIncidentCross (Fin k) i :=
      if q.1 then ⟨⟨(q.2.val,i),q.2.property⟩,Or.inr rfl⟩
      else ⟨⟨(i,q.2.val),Ne.symm q.2.property⟩,Or.inl rfl⟩
    have hLeft (q : HigherIncidentCross (Fin k) i) : ins (out q) = q := by
      apply Subtype.ext
      apply Subtype.ext
      by_cases h : q.val.val.1 = i
      · have ho : out q = (false,⟨q.val.val.2,fun he => q.val.property (h.trans he.symm)⟩) :=
          dif_pos h
        rw [ho]
        exact Prod.ext h.symm rfl
      · have he := q.property.resolve_left h
        have ho : out q = (true,⟨q.val.val.1,h⟩) := dif_neg h
        rw [ho]
        exact Prod.ext rfl he.symm
    have hc := Fintype.card_le_of_injective out (Function.LeftInverse.injective hLeft)
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_subtype_compl (fun j : Fin k => j = i)] at hc
    simp only [Fintype.card_fin,Fintype.card_subtype_eq] at hc
    have ha := Fintype.card_congr ex
    have hb := Fintype.card_congr ey
    simp only [Fintype.card_sum,Fintype.card_fin] at ha hb ⊢
    omega
  have hI (i : Fin k) : Function.Injective (N i).mulVec := by
    have hr := (higherRetainedRows A i).rank_le_card_height.trans (hCard i)
    have hd := (higherRetainedRows A i).mulVecLin.finrank_range_add_finrank_ker
    rw [← hNe i,Module.finrank_pi,Fintype.card_fin] at hd
    change (higherRetainedRows A i).rank + finrank ℂ (LinearMap.range (N i).mulVecLin) = E at hd
    have hn := (N i).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi,Fintype.card_fin] at hn
    change Function.Injective (N i).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    exact Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨hΦ,x,y,mk,hRad,hx,hy⟩ :=
    higher_actual_joined_raw_roster1703 ex ey G C hOnto B emb hMark hPure hDim
  obtain ⟨D,Fr,hFr,hK,_,hEval⟩ := higher_retained_normal_same_raw_reference1139
    ex ey x y mk Φ hΦ hRad hx hy N hI hNe Q hQ
  exact ⟨x,y,mk,D,Fr,hFr,hK,hEval⟩

#print axioms higher_actual_gauged_raw_reference1703
end RectangularH3.LowDeficit
