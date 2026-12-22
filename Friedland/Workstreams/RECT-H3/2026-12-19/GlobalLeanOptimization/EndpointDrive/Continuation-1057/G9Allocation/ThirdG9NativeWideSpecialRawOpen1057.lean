import ThirdG9NativeWideSpecialActualPay1057
import ThirdG8ActualProjection0134
import Mathlib.Data.Complex.Basic

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

private theorem g9_pure_actual_raw_open_of_book1057 {K I J C : Type*}
    [Field K] [Fintype I] [Fintype J] [Fintype C] {s : ℕ}
    (part : ℕ → C) (sel : ℕ → Prop)
    (hPay : ∀ r : ℕ, 0<r → r≤Fintype.card I →
       r*(Fintype.card I + Fintype.card J-r)-1 <
         ∑ j, g8RankDP0027 (g8ActualFibreSelections0134 (s:=s) part sel j) r) :
    let Raw := (Fin s × I) ⊕ (Fin s × J)
    ∃ Q : MvPolynomial Raw K, Q≠0 ∧ ∀ (z : Raw → K),
      eval z Q ≠ 0 →
      ∀ M : Matrix I J K,
        let X := fun a i => z (.inl (a,i))
        let Y := fun a j => z (.inr (a,j))
        G7OriginalDiagonal M X Y →
        G7OriginalBlockStar M part sel X Y → M=0 := by
  classical
  dsimp only
  let A := Fintype.card I
  let Raw := (Fin s × I) ⊕ (Fin s × J)
  let IX := {r : Fin (A+1) // 0<r.val}
  have hRank (R : IX) :
      ∃ Q : MvPolynomial Raw K, Q≠0 ∧
        ∀ (z : Raw→K) (M : Matrix I J K), M.rank=R.val.val →
          G7OriginalDiagonal M (fun a i => z (.inl (a,i))) (fun a j => z (.inr (a,j))) →
          G7OriginalBlockStar M part sel (fun a i => z (.inl (a,i))) (fun a j => z (.inr (a,j))) →
          eval z Q=0 := by
    let r := R.val.val
    have hRA : r≤A := Nat.lt_succ_iff.mp R.val.isLt
    have hStrict := hPay r R.property hRA
    obtain ⟨e,q',hq',hQ⟩ :=
      g8_actual_ordinary_projector_of_dp_margin0134 r s R.property part sel
        (fun (_ : Matrix I J K) _ _ => True) hStrict
    refine ⟨rename e.symm q',?_ ,?_⟩
    · intro hz
      apply hq'
      apply rename_injective _ e.symm.injective
      simpa using hz
    · intro z M hr hD hS
      rw [eval_rename]
      have hh := hQ M (fun a i => z (.inl (a,i))) (fun a j => z (.inr (a,j))) hr hD hS trivial
      have he : z ∘ e.symm =
          (fun i => Sum.elim (fun p : Fin s × I => z (.inl (p.1,p.2)))
            (fun p : Fin s × J => z (.inr (p.1,p.2))) (e.symm i)) := by
        funext i
        change z (e.symm i) = _
        cases e.symm i <;> simp
      rw [he]
      exact hh
  choose q' hq' hQ using hRank
  let Q : MvPolynomial Raw K := ∏ R : IX, q' R
  refine ⟨Q,Finset.prod_ne_zero_iff.mpr (fun i _ => hq' i),?_⟩
  intro z hz M hD hS
  by_cases h0 : M.rank = 0
  · have hSpan : Module.finrank K (Submodule.span K (Set.range M.col)) = 0 := by
      rw [← M.rank_eq_finrank_span_cols]
      exact h0
    rw [Submodule.finrank_eq_zero] at hSpan
    ext i j
    have hm : M.col j ∈ Submodule.span K (Set.range M.col) := Submodule.subset_span ⟨j,rfl⟩
    rw [hSpan] at hm
    exact congrFun ((Submodule.mem_bot K).mp hm) i
  · let R : IX := ⟨⟨M.rank,Nat.lt_succ_of_le M.rank_le_card_height⟩,Nat.pos_of_ne_zero h0⟩
    have he := hQ R z M rfl hD hS
    have hn : eval z (q' R) ≠ 0 := by
      intro hR
      apply hz
      rw [show Q = ∏ c : IX, q' c from rfl,map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ R) hR
    exact (hn he).elim

/-- Step A of the actual wider native roster, using the same original
slot for payment and the strict all-rank special-source ledger. -/
theorem g9_native_wide_special_raw_open1057
    {a b c R u q v t L : ℕ}
    (hR : R=u+(t-q)+v*t) (hc : c=u+1+v)
    (ht : 6≤t) (hq : 1≤q) (hqt : q≤t-2) (hv : (L-t+1)/2≤v)
    (ha : 2*t+1≤a) (hab : a≤b) (htR : t≤R)
    (hL : L+2=a+b) (hFour : 4*t≤L)
    (hGap : R+t*(L-t+1)=a*b) :
    let S := g9NativeSpecialRetained1057 hR hc
    let part := g9NativeSpecialPart1057 hR hc
    ∃ slot : G8OriginalStarPlacement0245 S.card part,
      let pay d := (g8_original_star_shape0245 part slot (g9_native_t_donor0453 hc d)).degree
      (∀ d,pay d<t) ∧ (∀ d,pay d=0 ∨ 3≤pay d) ∧
      (∑ d,pay d)=(q*(L-2*t+q+1)+1)/2 ∧
      (∀ p, (¬∃ d, g9_native_t_donor0453 hc d=p) → slot p=none) ∧
      (∀ p, (g8_original_star_shape0245 part slot p).legal (max 3 q+1)) ∧
      (let Raw := (Fin S.card × Fin (a-(t-q))) ⊕ (Fin S.card × Fin (b-(t-q)))
       ∃ Q : MvPolynomial Raw ℂ, Q≠0 ∧
        ∀ (z : Raw → ℂ), eval z Q ≠ 0 → ∀ M : Matrix (Fin (a-(t-q))) (Fin (b-(t-q))) ℂ,
          let X := fun i k => z (.inl (i,k))
          let Y := fun i k => z (.inr (i,k))
          G7OriginalDiagonal M X Y →
          G7OriginalBlockStar M part (g8_original_star_selector0245 part slot) X Y → M=0) := by
  classical
  dsimp only
  obtain ⟨slot,hPay,hClean,hMass,hNone,hLegal,hStrict⟩ :=
    g9_native_wide_special_actual_pay1057 hR hc ht hq hqt hv ha hab htR hL hFour hGap
  refine ⟨slot,hPay,hClean,hMass,hNone,hLegal,?_⟩
  exact g9_pure_actual_raw_open_of_book1057 (K:=ℂ) (I:=Fin (a-(t-q))) (J:=Fin (b-(t-q)))
    (g9NativeSpecialPart1057 hR hc) (g8_original_star_selector0245 _ slot)
    (by simpa only [Fintype.card_fin] using hStrict)

end
end RectangularH3.ThirdG9
