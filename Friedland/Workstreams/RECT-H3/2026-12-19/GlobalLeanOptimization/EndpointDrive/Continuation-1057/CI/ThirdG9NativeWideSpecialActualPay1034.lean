import ThirdG9StepBWideLegal1034
import ThirdG9ActualSpecialPureBudget0245
import ThirdG9StepBSpecialPay0453

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

/-- Step A of the actual wider native roster, using the same original
slot for payment and the strict all-rank special-source ledger. -/
theorem g9_native_wide_special_actual_pay1034
    {a b c R u q v t L : ℕ}
    (hR : R=u+(t-q)+v*t) (hc : c=u+1+v)
    (ht : 6≤t) (hq : 1≤q) (hqt : q≤t-2) (hv : (L-t+1)/2≤v)
    (ha : 2*t+1≤a) (hab : a≤b) (htR : t≤R)
    (hL : L+2=a+b) (hFour : 4*t≤L)
    (hGap : R+t*(L-t+1)=a*b) :
    let own := g9NativePhysicalOwners0331 hR hc
    let p := g9NativeSpecialReceiver0922 hc
    let S := Finset.univ.filter (fun j => own j ≠ p)
    let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
    let part := fun j : ℕ => if hj : j<S.card then own (ord ⟨j,hj⟩).val else p
    ∃ slot : G8OriginalStarPlacement0245 S.card part,
      let pay d := (g8_original_star_shape0245 part slot (g9_native_t_donor0453 hc d)).degree
      (∀ d,pay d<t) ∧ (∀ d,pay d=0 ∨ 3≤pay d) ∧
      (∑ d,pay d)=(q*(L-2*t+q+1)+1)/2 ∧
      (∀ p, (¬∃ d, g9_native_t_donor0453 hc d=p) → slot p=none) ∧
      (∀ p, (g8_original_star_shape0245 part slot p).legal (max 3 q+1)) ∧
      (∀ r : ℕ, 0<r → r≤a-(t-q) →
        r*((a-(t-q))+(b-(t-q))-r)-1 <
          ∑ j, g8RankDP0027 (g8ActualFibreSelections0134 (s:=S.card) part
            (g8_original_star_selector0245 part slot) j) r) := by
  classical
  dsimp only
  let own := g9NativePhysicalOwners0331 hR hc
  let p := g9NativeSpecialReceiver0922 hc
  let S := Finset.univ.filter (fun j => own j ≠ p)
  let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
  let part := fun j : ℕ => if hj : j<S.card then own (ord ⟨j,hj⟩).val else p
  have hOld (d : Fin v) (i : Fin t) : g9_native_t_labels0453 hR d i∈S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change g9NativePhysicalOwners0331 hR hc (g9_native_t_labels0453 hR d i) ≠ p
    rw [g9_native_t_labels_owner0453]
    intro h
    have hh := congrArg Fin.val h
    change u+1+d.val=u at hh
    omega
  have hRead (x : Fin S.card) : part x.val=own (ord x).val := by simp [part,x.isLt]
  obtain ⟨slot,hPay,hExc,hSum,hNone,hLegal⟩ :=
    g9_stepA_wide_native_legal_payment1034 hR hc ht hFour hq hqt hv S hOld part hRead
  let pay d := (g8_original_star_shape0245 part slot (g9_native_t_donor0453 hc d)).degree
  have hCard : S.card=R-(t-q) := g9_stepB_special_complement0453 hR hc
  let A := a-(t-q)
  let B := b-(t-q)
  let D := q*(L-2*t+q+1)
  have hA' : (A:ℤ)=(a:ℤ)-(t-q:ℤ) := by
    dsimp [A]; rw [Nat.cast_sub (by omega : t-q≤a),Nat.cast_sub (by omega : q≤t)]
  have hB' : (B:ℤ)=(b:ℤ)-(t-q:ℤ) := by
    dsimp [B]; rw [Nat.cast_sub (by omega : t-q≤b),Nat.cast_sub (by omega : q≤t)]
  have hN : (S.card:ℤ)=(R:ℤ)-(t-q:ℤ) := by
    rw [hCard,Nat.cast_sub (by omega : t-q≤R),Nat.cast_sub (by omega : q≤t)]
  have hD : (D:ℤ)=(q:ℤ)*((A:ℤ)+B-q-1) := by
    have hH' : ((L-2*t+q+1:ℕ):ℤ)=(A:ℤ)+B-q-1 := by
      rw [hA',hB']
      push_cast [Nat.cast_sub (by omega : 2*t≤L)]
      omega
    dsimp [D]
    rw [Nat.cast_mul,hH']
  have hGap' : (R:ℤ)+(t:ℤ)*((L:ℤ)-t+1)=(a:ℤ)*b := by
    have hs' := congrArg (fun n : ℕ => (n:ℤ)) hGap
    push_cast [Nat.cast_sub (by omega : t≤L)] at hs'
    exact hs'
  have hG := g9_actual_special_budget0245 (a:ℤ) (b:ℤ) (L:ℤ) (t:ℤ) (q:ℤ) (R:ℤ) (by omega) hGap'
  change ((R:ℤ)-(t-q))+(q:ℤ)*(((a:ℤ)-(t-q))+((b:ℤ)-(t-q))-q-1)=
    ((a:ℤ)-(t-q))*((b:ℤ)-(t-q)) at hG
  rw [←hA',←hB',←hN,←hD] at hG
  have hArea : S.card+D=A*B := by exact_mod_cast hG
  have hEdgeMass : D≤2*(∑ b, (g8_original_star_shape0245 part slot b).degree) := by
    let T := g9_native_t_donor0453 hc
    let sh := g8_original_star_shape0245 part slot
    have hh : (∑ d,pay d)≤∑ b,(sh b).degree := by
      change (∑ d,(sh (T d)).degree)≤_
      rw [←Finset.sum_image (fun i _ j _ h => T.injective h)]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    change (∑ d,pay d)=(D+1)/2 at hSum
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
