import ThirdG8GuardedFullCover2342
import ThirdG8CommonRecipient1552

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
universe wI wJ
variable {K : Type*} {I : Type wI} {J : Type wJ} [Field K] [Fintype I] [Fintype J]

/-- Specialize the actual finite charts to the original raw factors.
Only occupied charts with strict parameter deficit are needed. The
equation in the conclusion vanishes on the original physical labels,
rather than on the projective form's own coordinates or on a resampling
of either block. The strict G8 inequality is the explicit remaining
mathematical input `hBudget`; it is not assumed by the chart generator. -/
theorem g8_raw_projection_of_strict_guarded_budget2342 {B : Type*} (r : ℕ) (hr : 0<r)
    (s : ℕ) (part : ℕ → B) (sel : ℕ → Prop)
    (Gate : Matrix I J K → (Fin s → I → K) → (Fin s → J → K) → Prop)
    (hBudget : ∀ (M : Matrix I J K) X Y,
      M.rank = r → G7OriginalDiagonal M X Y → G7OriginalBlockStar M part sel X Y → Gate M X Y →
      ∀ (a : K), a ≠ 0 → ∀ (row : Fin r ↪ I) (col : Fin r ↪ J) (cost : Fin s → ℕ),
        G8GuardedLedger2342 (a • M) row col part sel X Y cost →
        r * (Fintype.card I + Fintype.card J - r) - 1 < ∑ j, cost j) :
    let n := s * (Fintype.card I + Fintype.card J)
    ∃ (e : ((Fin s × I) ⊕ (Fin s × J)) ≃ Fin n)
      (Q : MvPolynomial (Fin n) K), Q ≠ 0 ∧
      ∀ (M : Matrix I J K) X Y,
        M.rank = r → G7OriginalDiagonal M X Y → G7OriginalBlockStar M part sel X Y → Gate M X Y →
        eval (fun i => Sum.elim (fun p : Fin s × I => X p.1 p.2)
          (fun p : Fin s × J => Y p.1 p.2) (e.symm i)) Q = 0 := by
  classical
  dsimp only
  let n := s * (Fintype.card I + Fintype.card J)
  let Coord := (Fin s × I) ⊕ (Fin s × J)
  have hc : Fintype.card Coord = n := by
    simp [Coord,n,Nat.mul_add]
  let e : Coord ≃ Fin n := Fintype.equivFinOfCardEq hc
  obtain ⟨T,hT,F,hCover⟩ := g8_all_block_labels_guarded2342 (K := K) (I := I) (J := J)
    r hr s part sel
  let C := {c : T // (F c).raw.m < n ∧ (F c).raw.D ≠ 0}
  let hTC : Fintype C := @Subtype.fintype T _ _ hT
  let m (c : C) := (F c.val).raw.m
  let d (c : C) : MvPolynomial (Fin (m c)) K := (F c.val).raw.D
  let u (c : C) (i : Fin n) : Localization.Away (d c) :=
    Sum.elim (fun p : Fin s × I => (F c.val).raw.X p.1 p.2)
      (fun p : Fin s × J => (F c.val).raw.Y p.1 p.2) (e.symm i)
  obtain ⟨Q,hQ,hProj⟩ := @donor_finite_chart_projection K _ C hTC n
    m (fun c => c.property.1) d (fun c => c.property.2) u
  refine ⟨e,Q,hQ,?_⟩
  intro M X Y hR hD hS hG
  obtain ⟨c,a,ha,hRead,cost,hLedger,hCount⟩ := hCover M X Y hR hD hS
  obtain ⟨z,hz,_,hX,hY⟩ := hRead
  have hSmall := hBudget M X Y hR hD hS hG a ha (F c).row (F c).col cost hLedger
  have hm : (F c).raw.m < n := by dsimp [n]; omega
  have hd : (F c).raw.D ≠ 0 := by
    intro he
    apply hz
    rw [he,map_zero]
  let c' : C := ⟨c,hm,hd⟩
  have hPhysical : (fun i => g7PathEval (d c') z hz (u c' i)) =
      fun i => Sum.elim (fun p : Fin s × I => X p.1 p.2)
        (fun p : Fin s × J => Y p.1 p.2) (e.symm i) := by
    funext i
    dsimp [u]
    cases he : e.symm i with
    | inl p => exact congrFun (hX p.1) p.2
    | inr p => exact congrFun (hY p.1) p.2
  have h := hProj c' z hz
  change eval (fun j => g7PathEval (d c') z hz (u c' j)) Q = 0 at h
  rwa [hPhysical] at h

#print axioms g8_raw_projection_of_strict_guarded_budget2342
end RectangularH3.ThirdG9
