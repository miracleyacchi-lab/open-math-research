import ThirdG9StepBWideLegal1034
import ThirdG9NativeSelectorTargets1034
import ThirdG9ActualSpecialPureBudget0245
import ThirdG9StepBSpecialPay0453
import ThirdG9FullOwnerNativeBin0922
import ThirdG9StepBSlotPayment0945
import ThirdG9StepBEvenConcrete0945

namespace RectangularH3.ThirdG9
open scoped BigOperators
open Matrix MvPolynomial
noncomputable section

/-- The wider even branch pays Step A from its actual special-owner
complement, with no exceptional donor. The membership of each target
of this schedule is returned using the same chronological original
labels, not a second choice of paid centres. -/
theorem g9_even_wide_same_special_budget1034 {J : Type*} [Fintype J]
    {a b c R u q v t L : ℕ}
    (hR : R=u+(t-q)+v*t) (hc : c=u+1+v)
    (ht : 6≤t) (hq : 1≤q) (hqt : q≤t-2) (hv : (L-t+1)/2≤v)
    (ha : 2*t+1≤a) (hab : a≤b) (htR : t≤R)
    (hL : L+2=a+b) (hFour : 4*t≤L)
    (hGap : R+t*(L-t+1)=a*b) (hCritical : a*b*c≤R*(L+c))
    (hEven : ((t-1)*(L-t))%2=0)
    (l k : J → Fin R) (rev : J → Bool) :
    let own := g9NativePhysicalOwners0331 hR hc
    let wt := g9NativeTwoSizeWeight0945 hR hc
    let p := g9NativeSpecialReceiver0922 hc
    let S := Finset.univ.filter (fun j => own j ≠ p)
    let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
    let part := fun j : ℕ => if hj : j<S.card then own (ord ⟨j,hj⟩).val else p
    ∃ slot : G8OriginalStarPlacement0245 S.card part,
    let pay d := (g8_original_star_shape0245 part slot (g9_native_t_donor0453 hc d)).degree
    let paid := (Finset.univ.filter (fun d => 0<pay d)).image
      (fun d => g9NativeWeightLabel0922 hR (by omega) d (pay d))
    ∃ assigned : Fin u → Finset (Fin R),
    ∃ star : Fin R → Option (Fin c), ∃ target : Fin R → Finset (Fin c),
      (∀ k, (∑ j∈assigned k, wt j)=(t-1)*(L-t)/2) ∧
      (∀ k i, i∈assigned k ↔ target i={g9NativeSingletonReceiver0922 hc k}) ∧
      (∀ j, j∈paid ↔ target j={p}) ∧
      (∀ i : Fin S.card, target (ord i).val={p} ↔
        g8_original_star_selector0245 part slot i.val) ∧
      (∀ i, target i={p} → star i=some p) ∧
      (∀ r : ℕ, 0<r → r≤a-(t-q) →
        r*((a-(t-q))+(b-(t-q))-r)-1 <
          ∑ j, g8RankDP0027 (g8ActualFibreSelections0134 (s:=S.card) part
            (g8_original_star_selector0245 part slot) j) r) ∧
      (∀ j (x : G9LiteralBinColumns0857 (a:=a) (b:=b) id own star l j),
        g9LiteralColumnInside0412 (g9LiteralBinReceivers0857 id j) own
          (g9LiteralMaskedExtra0857 target) l x.val) ∧
      (∀ j : Fin c, ∃ p, j∈g9LiteralBinReceivers0857 id p) ∧
      (∀ d : Fin v,
        let j := g9_native_t_donor0453 hc d
        ∃ x : G9SameOriginalRaw0412 a b R → ℂ,
          Function.Surjective ((g9OriginalRawBlock0453 own (g9LiteralMaskedExtra0857 target)
            l k rev (g9LiteralBinReceivers0857 id j)
            (Subtype.val : G9LiteralBinColumns0857 id own star l j → G9Col0412 a b c R J)).map (eval x)).mulVec) := by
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
  obtain ⟨assigned,star₀,target,hMass,hTarget,hPaid,hsel,hcover,_⟩ :=
    g9_even_concrete_native_schedule0945 hR hc (by omega) (by omega) (by omega) (by omega)
      htR hL hFour hGap hCritical hEven l k rev pay hPay none (fun d _ => hExc d) hSum
  let star (i : Fin R) := if target i={p} then some p else star₀ i
  have hST (i : Fin R) (h : target i={p}) : star i=some p := if_pos h
  have hsel' (j : Fin c) (x : G9LiteralBinColumns0857 (a:=a) (b:=b) id own star l j) :
      g9LiteralColumnInside0412 (g9LiteralBinReceivers0857 id j) own
        (g9LiteralMaskedExtra0857 target) l x.val := by
    rcases x with ⟨x,hx⟩
    rcases x with o|e
    · exact hsel j ⟨.inl o,by rcases o with ⟨o,w|w|w⟩ <;> exact hx⟩
    · change star (l e)=some j at hx
      by_cases he : target (l e)={p}
      · have hj := Option.some.inj ((hST (l e) he).symm.trans hx)
        subst j
        intro m hm
        have hm' : m≠p := by simpa [g9LiteralBinReceivers0857] using hm
        simp [g9LiteralMaskedExtra0857,he,hm']
      · exact hsel j ⟨.inr e,by simpa only [star,if_neg he] using hx⟩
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
  refine ⟨slot,assigned,star,target,hMass,hTarget,hPaid,
    g9_native_selector_targets1034 hR hc (by omega) S hOld part hRead slot hNone
      (max 3 q+1) hLegal target p hPaid,hST,hPure,hsel',hcover,?_⟩
  intro d
  let d' := g9_native_t_donor0453 hc d
  have hD' : g9LiteralBinReceivers0857 id d' = {d'} := by
    ext j; simp [g9LiteralBinReceivers0857]
  have hEq : R=t+(a-t)*(b-t) := by
    have hh := g9_actual_special_budget0245 (a:ℤ) (b:ℤ) (L:ℤ) (t:ℤ) 0 (R:ℤ) (by omega) hGap'
    have he : (R:ℤ)-t=((a:ℤ)-t)*((b:ℤ)-t) := by simpa using hh
    have he' : ((R-t:ℕ):ℤ)=(((a-t)*(b-t):ℕ):ℤ) := by
      push_cast [Nat.cast_sub htR,Nat.cast_sub (by omega : t≤a),Nat.cast_sub (by omega : t≤b)]
      exact he
    have hn : R-t=(a-t)*(b-t) := by exact_mod_cast he'
    omega
  exact g9_full_owner_native_bin_hlocal0922 id own star target l k rev d'
    (g9_native_t_labels0453 hR d) hD' (g9_native_t_labels_owner0453 hR hc d)
    (by omega) (by omega) hEq

end
end RectangularH3.ThirdG9
