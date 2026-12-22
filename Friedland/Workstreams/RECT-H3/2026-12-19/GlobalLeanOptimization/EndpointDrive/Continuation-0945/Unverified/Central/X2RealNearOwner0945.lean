import X2NearPrescribedSpan0922
import X2NextFullHornerTable0922

namespace RectangularH3.X2
open Module LinearMap Submodule Polynomial
open scoped BigOperators

/-- The exact projected second-axis labels of §8.40: X₀,…,X_d, the
inserted links, and the terminal coordinate. A missing link is not a
free coordinate. -/
abbrev NearAxis0945 (d : ℕ) (linked : ℕ → Bool) :=
  (Fin (d+1) ⊕ {j : Fin d // linked j.val = true}) ⊕ Unit

noncomputable def nearAxisCoefficient0945 (d : ℕ) (linked : ℕ → Bool)
    (D₁ : Polynomial ℂ) (ε : ℂ) (t : ℕ) : NearAxis0945 d linked → ℂ := by
  let x (j : ℕ) : NearAxis0945 d linked → ℂ :=
    if hj : j ≤ d then Pi.single (.inl (.inl ⟨j,by omega⟩)) 1 else 0
  let link (j : ℕ) : NearAxis0945 d linked → ℂ :=
    if hj : j < d ∧ linked j = true then
      Pi.single (.inl (.inr ⟨⟨j,hj.1⟩,hj.2⟩)) 1 else 0
  let tail : NearAxis0945 d linked → ℂ := Pi.single (.inr ()) 1
  exact fun i => (nearCoeff0857 d linked (fun j => x j i) (fun j => link j i)
    (C (x d i)-D₁ * C (tail i)) (C (tail i)) t).eval ε

/-- The entire specified coefficient bank, not a rank completion or a
different Horner table, spans the original coordinate geometry. -/
theorem near_axis_coefficient_top0945 (d p : ℕ) (hd : 0 < d)
    (linked : ℕ → Bool) (D₁ : Polynomial ℂ) (ε : ℂ) (hε : ε ≠ 0)
    (hfit : (nearRev0857 d linked (fun _ => (0:ℂ)) (fun _ => 0) d).length+2 ≤ p) :
    Submodule.span ℂ (Set.range (fun t : Fin p =>
      nearAxisCoefficient0945 d linked D₁ ε t.val)) = ⊤ := by
  let I := NearAxis0945 d linked
  let x (j : ℕ) : I → ℂ :=
    if hj : j ≤ d then Pi.single (.inl (.inl ⟨j,by omega⟩)) 1 else 0
  let link (j : ℕ) : I → ℂ :=
    if hj : j < d ∧ linked j = true then
      Pi.single (.inl (.inr ⟨⟨j,hj.1⟩,hj.2⟩)) 1 else 0
  let tail : I → ℂ := Pi.single (.inr ()) 1
  obtain ⟨hx,hl,ht⟩ := near_prescribed_span0922 d p hd linked x link tail D₁ ε hε hfit
  let W := Submodule.span ℂ (Set.range (fun t : Fin p =>
    nearAxisCoefficient0945 d linked D₁ ε t.val))
  have hc (j : I) : (Pi.basisFun ℂ I) j ∈ W := by
    rw [Pi.basisFun_apply]
    rcases j with (j|j)|⟨⟩
    · have hxj : x j.val = Pi.single (.inl (.inl j)) 1 := by
        rw [show x j.val = _ from dif_pos (Nat.le_of_lt_succ j.isLt)]
      rw [← hxj]
      exact hx j.val (Nat.le_of_lt_succ j.isLt)
    · have hlj : link j.val.val = Pi.single (.inl (.inr j)) 1 := by
        rw [show link j.val.val = _ from dif_pos (And.intro j.val.isLt j.property)]
      rw [← hlj]
      exact hl j.val.val j.val.isLt j.property
    · exact ht
  change W = ⊤
  apply top_unique
  rw [← (Pi.basisFun ℂ I).span_eq]
  exact Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hc j)

/-- Use the same chosen root/extractor pair and the literal §8.40
coordinate bank on this owner. The full span input is supplied; only
the original physical frame and next/out dimension budgets remain. -/
theorem actual_near_owner_bank0945
    {m n b r : ℕ} {T : Type*} [Fintype T]
    (d dOut : ℕ) (hd : 0 < d) (linked : ℕ → Bool)
    (D : ℕ → ℂ) (D₁ : Polynomial ℂ) (ε : ℂ) (hε : ε ≠ 0)
    (hfit : (nearRev0857 d linked (fun _ => (0:ℂ)) (fun _ => 0) d).length+2 ≤ m)
    (w : Fin d → Fin m → ℂ) (hw : LinearIndependent ℂ w)
    (s : Fin m ⊕ T → ℂ) (hs : Function.Injective (s ∘ Sum.inl))
    (p : (Fin m ⊕ T) ↪ Fin r) (pn : Fin n ↪ Fin r)
    (hdj : Disjoint (Set.range p) (Set.range pn)) (y₀ : Fin r → Fin b → ℂ)
    (Ui : Submodule ℂ (Fin b → ℂ))
    (P : (Fin b → ℂ) →ₗ[ℂ] (NearAxis0945 d linked → ℂ))
    (Kill : Submodule ℂ (Fin m ⊕ T → ℂ))
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hUi : finrank ℂ Ui = finrank ℂ (Fin m ⊕ T → ℂ))
    (hdn : d ≤ n)
    (hNext : finrank ℂ Ui + (n-d) ≤ finrank ℂ (Fin b → ℂ))
    (hKd : finrank ℂ Kill ≤ dOut)
    (hOut : finrank ℂ Ui + (dOut-finrank ℂ Kill) ≤ finrank ℂ (Fin b → ℂ)) :
    ∃ (v : Fin d → Fin n → ℂ)
      (F : (Fin m ⊕ T → ℂ) ≃ₗ[ℂ] Ui)
      (Next Out : Submodule ℂ (Fin b → ℂ)) (y : Fin r → Fin b → ℂ),
      let J := Ui.subtype.comp F.toLinearMap
      Function.Surjective (P.comp J) ∧
      (∀ t, t ∉ Set.range p → t ∉ Set.range pn → y t = y₀ t) ∧
      (∀ j : Fin m ⊕ T, P (y (p j)) =
        ∑ i : Fin (Fintype.card (Fin m)), basicHorner0203 D (Fintype.card (Fin m)) i (s j) •
          nearAxisCoefficient0945 d linked D₁ ε i.val) ∧
      (∀ l, y (p l) = J (literalCoordinate0330 l)) ∧
      Next = Submodule.span ℂ (Set.range (y ∘ pn)) ∧
      (Next.mkQ.comp J).ker =
        Submodule.span ℂ (Set.range (fun i : Fin d => Sum.elim (w i) (fun _ : T => 0))) ∧
      (Out.mkQ.comp J).ker = Kill ∧
      (∀ i l,
        (∑ j, w i j * y (p (.inl j)) l) + (∑ j, v i j * y (pn j) l) = 0) := by
  apply actual_next_cancel_with_full_horner_table0922 d dOut w hw D s hs
    (nearAxisCoefficient0945 d linked D₁ ε) _ p pn hdj y₀ Ui P Kill hP hUi hdn hNext hKd hOut
  rw [Fintype.card_fin]
  exact near_axis_coefficient_top0945 d m hd linked D₁ ε hε hfit

end RectangularH3.X2
