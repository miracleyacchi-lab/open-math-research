import ThirdG9StepBWideLegal1034
import ThirdG9ActualSpecialPureBudget0245
import ThirdG9NativeSpecialExactArea1057
import ThirdG9StepBSpecialPay0453

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

/-- Canonical special owner complement in the actual old order. -/
def g9NativeSpecialRetained1057 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) : Finset (Fin R) :=
  Finset.univ.filter (fun j => g9NativePhysicalOwners0331 hR hc j ≠ (⟨u,by omega⟩ : Fin c))

def g9NativeSpecialPart1057 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (i : ℕ) : Fin c :=
  let S := g9NativeSpecialRetained1057 hR hc
  let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
  if hi : i<S.card then g9NativePhysicalOwners0331 hR hc (ord ⟨i,hi⟩).val
  else (⟨u,by omega⟩ : Fin c)

/-- Step A of the actual wider native roster, using the same original
slot for payment and the strict all-rank special-source ledger. -/
theorem g9_native_wide_special_actual_pay1057
    {a b c R u q v t L : ℕ}
    (hR : R=u+(t-q)+v*t) (hc : c=u+1+v)
    (ht : 6≤t) (hq : 1≤q) (hqt : q≤t-2) (hv : (L-t+1)/2≤v)
    (ha : 2*t+1≤a) (hab : a≤b) (htR : t≤R)
    (hL : L+2=a+b) (hFour : 4*t≤L)
    (hGap : R+t*(L-t+1)=a*b) :
    let S := g9NativeSpecialRetained1057 hR hc
    let part := g9NativeSpecialPart1057 hR hc
    ∃ slot : G8OriginalStarPlacement0245 S.card part,
      let pay (d : Fin v) : ℕ := (g8_original_star_shape0245 part slot (g9_native_t_donor0453 hc d)).degree
      (∀ d : Fin v,pay d<t) ∧ (∀ d : Fin v,pay d=0 ∨ 3≤pay d) ∧
      (∑ d : Fin v,pay d)=(q*(L-2*t+q+1)+1)/2 ∧
      (∀ p : Fin c, (¬∃ d : Fin v, g9_native_t_donor0453 hc d=p) → slot p=none) ∧
      (∀ p : Fin c, (g8_original_star_shape0245 part slot p).legal (max 3 q+1)) ∧
      (∀ r : ℕ, 0<r → r≤a-(t-q) →
        r*((a-(t-q))+(b-(t-q))-r)-1 <
          ∑ j : Fin c, g8RankDP0027 (g8ActualFibreSelections0134 (s:=S.card) part
            (g8_original_star_selector0245 part slot) j) r) := by
  classical
  dsimp only
  let own := g9NativePhysicalOwners0331 hR hc
  let p := (⟨u,by omega⟩ : Fin c)
  let S := g9NativeSpecialRetained1057 hR hc
  let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
  let part := g9NativeSpecialPart1057 hR hc
  have hOld (d : Fin v) (i : Fin t) : g9_native_t_labels0453 hR d i∈S := by
    unfold S g9NativeSpecialRetained1057
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change g9NativePhysicalOwners0331 hR hc (g9_native_t_labels0453 hR d i) ≠ p
    rw [g9_native_t_labels_owner0453]
    intro h
    have hh := congrArg Fin.val h
    change u+1+d.val=u at hh
    omega
  have hRead (x : Fin S.card) : part x.val=own (ord x).val := by
    change (if hj : x.val<S.card then own (ord ⟨x.val,hj⟩).val else p)=own (ord x).val
    rw [dif_pos x.isLt]
  obtain ⟨slot,hPay,hExc,hSum,hNone,hLegal⟩ :=
    g9_stepA_wide_native_legal_payment1034 hR hc ht hFour hq hqt hv S hOld part hRead
  let pay (d : Fin v) : ℕ := (g8_original_star_shape0245 part slot (g9_native_t_donor0453 hc d)).degree
  have hCard : S.card=R-(t-q) := g9_stepB_special_complement0453 hR hc
  let A := a-(t-q)
  let B := b-(t-q)
  let D := q*(L-2*t+q+1)
  obtain ⟨hArea,hD⟩ := g9_native_special_exact_area1057
    (by omega : q≤t) (by omega : t≤a) (by omega : t≤b) htR hL hFour hGap
  rw [←hCard] at hArea
  have hEdgeMass : D≤2*(∑ b, (g8_original_star_shape0245 part slot b).degree) := by
    let T := g9_native_t_donor0453 hc
    let sh := g8_original_star_shape0245 part slot
    have hh : (∑ d : Fin v,pay d)≤∑ b,(sh b).degree := by
      calc
        (∑ d : Fin v,pay d) = ∑ b ∈ Finset.univ.image T,(sh b).degree := by
          rw [Finset.sum_image (fun i _ j _ h => T.injective h)]
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    change (∑ d : Fin v,pay d)=(D+1)/2 at hSum
    change D≤2*(∑ b,(sh b).degree)
    omega
  have hPure (r : ℕ) (hr : 0<r) (hrA : r≤A) :=
    g9_actual_special_pure_strict_budget0245 part (g8_original_star_selector0245 part slot)
      (g8_original_star_shape0245 part slot) A B t q D r ht hq (by omega)
      (by dsimp [A]; omega) (by dsimp [A,B]; omega) hr hrA hArea hD
      (g8_original_star_shape_flags0245 part slot) hLegal hEdgeMass
  exact ⟨slot,hPay,hExc,hSum,hNone,hLegal,hPure⟩

end
end RectangularH3.ThirdG9
