import ThirdG8ActualProjection0134
import ThirdG9OrdinaryPureMargin1207
import ThirdG9NativeOrdinaryPhysicalLocal1207
import ThirdG9NativeOrdinaryWidth1207
import ThirdG9NativeOrdinaryMass1207

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

private theorem g9_ordinary_actual_raw_open_of_book1207 {K I J C : Type*}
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

/-- Pay the genuine ordinary chronological book with the exact Step B
stock, and consume the resulting finite raw open in the original marked
physical singleton block. -/
theorem g9_native_ordinary_paid_hlocal1207 {a b R c u s v t L : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ht : 2≤t) (hs : s≤t)
    (ha : 2*t+1≤a) (hab : a≤b) (hL : L+2=a+b) (htL : t≤L)
    (hGap : R+t*(L-t+1)=a*b) (hEven : ((t-1)*(L-t))%2=0)
    (p : Fin u) (star : Fin R → Option (Fin c)) (target : Fin R → Finset (Fin c))
    (chosen : Finset (Fin R))
    (hDonors : ∀ i∈chosen, u≤(g9NativePhysicalOwners0331 hR hc i).val)
    (hWeight : (∑ i∈chosen,g9NativeTwoSizeWeight0945 hR hc i)=(t-1)*(L-t)/2) :
    let own := g9NativePhysicalOwners0331 hR hc
    let key := g9NativeChronologicalKey0453 hR
    let P := g9NativeSingletonReceiver0922 hc p
    (∀ i∈chosen, target i={P}) →
    (∀ i, target i={P} → star i=some P) →
    let E := G9NativeOrderedEdges1034 own key
    let l := fun e : E => (g9_native_weighted_pick1034 own key e).earlier
    let k := fun e : E => (g9_native_weighted_pick1034 own key e).later
    let rev := fun e : E => (g9_native_weighted_pick1034 own key e).reverse
    let U := G9LiteralBinColumns0857 (a:=a) (b:=b) id own star l P
    ∃ x : G9SameOriginalRaw0412 a b R → ℂ,
      Function.Surjective ((g9OriginalRawBlock0453 own (g9LiteralMaskedExtra0857 target)
        l k rev {P} (Subtype.val : U → G9Col0412 a b c R E)).map (eval x)).mulVec := by
  classical
  dsimp only
  let own := g9NativePhysicalOwners0331 hR hc
  let key := g9NativeChronologicalKey0453 hR
  let P := g9NativeSingletonReceiver0922 hc p
  let S := Finset.univ.filter (fun i => own i≠P)
  let ord := g9RestrictedChronological0453 key S
  let part := fun j : ℕ => if hj : j<S.card then own (ord ⟨j,hj⟩).val else P
  let sel := fun j : ℕ => ∃ i : Fin S.card, i.val=j ∧ (ord i).val∈chosen
  let A := a-1
  let B := b-1
  let D := (t-1)*(L-t)
  have htR : t≤R := by
    have hL' : (L:ℤ)=(a:ℤ)+b-2 := by omega
    have hG : (R:ℤ)+(t:ℤ)*((L:ℤ)-t+1)=(a:ℤ)*b := by
      have h := congrArg (fun x : ℕ => (x:ℤ)) hGap
      push_cast [Nat.cast_sub htL] at h
      exact h
    have h := g9_actual_special_budget0245 (a:ℤ) (b:ℤ) (L:ℤ) (t:ℤ) 0 (R:ℤ) hL' hG
    have hN : 0≤((a:ℤ)-t)*((b:ℤ)-t) := mul_nonneg (by omega) (by omega)
    simp only [sub_zero] at h
    omega
  have hL' : (L:ℤ)=(a:ℤ)+b-2 := by omega
  have hG : (R:ℤ)+(t:ℤ)*((L:ℤ)-t+1)=(a:ℤ)*b := by
    have h := congrArg (fun x : ℕ => (x:ℤ)) hGap
    push_cast [Nat.cast_sub htL] at h
    exact h
  obtain ⟨tag,_,_⟩ := g9_native_ordinary_head_tag1207 hR hc p
  have hCard : 1+S.card=R := by
    simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr tag
  have hA : 2*t≤A := by dsimp [A]; omega
  have hAB : A≤B := by dsimp [A,B]; omega
  have hArea : S.card+D=A*B := by
    have h : (R:ℤ)-1 + ((t:ℤ)-1)*((L:ℤ)-t) = ((a:ℤ)-1)*((b:ℤ)-1) :=
      g9_literal_singleton_budget0203 a b L t R hL' hG
    have hN : ((S.card+D:ℕ):ℤ)=((A*B:ℕ):ℤ) := by
      dsimp [A,B,D]
      push_cast [Nat.cast_sub (by omega : 1≤t),Nat.cast_sub htL,
        Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b)]
      have hSC : (S.card:ℤ)=(R:ℤ)-1 := by omega
      rwa [hSC]
    exact_mod_cast hN
  have hDem : (D:ℤ)=(t-1:ℤ)*((A:ℤ)+B-t) := by
    dsimp [A,B,D]
    push_cast [Nat.cast_sub (by omega : 1≤t),Nat.cast_sub htL,
      Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b)]
    rw [hL']
    ring
  have hSize : A+B-1≤S.card := by
    have hr := g9_actual_special_budget0245 (a:ℤ) (b:ℤ) (L:ℤ) (t:ℤ) 0 (R:ℤ) hL' hG
    simp only [sub_zero] at hr
    have hp : (t:ℤ)≤((a:ℤ)-t-1)*((b:ℤ)-t-1) := by
      calc
        (t:ℤ)=(t:ℤ)*1 := by ring
        _ ≤ ((a:ℤ)-t-1)*((b:ℤ)-t-1) := mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have hZ : (a:ℤ)+b-3≤(S.card:ℤ) := by
      have hc' : (S.card:ℤ)=(R:ℤ)-1 := by omega
      rw [hc']
      nlinarith only [hp,hr]
    dsimp [A,B]
    omega
  have hRead (i : Fin S.card) : part i.val=own (ord i).val := by
    simp [part,i.isLt]
  have hWidth (o : Fin c) :=
    g9_native_ordinary_width1207 hR hc hs (by omega) S part hRead sel o
  have hMass0 := g9_native_ordinary_mass1207 hR hc (by omega) p chosen hDonors
  have hMass : 2*(∑ o,g8OneWayStarMass0203 (g8ActualFibreSelections0134 (s:=S.card) part sel o))=D := by
    change (∑ o,g8OneWayStarMass0203 (g8ActualFibreSelections0134 (s:=S.card) part sel o))= _ at hMass0
    rw [hMass0,hWeight]
    dsimp [D]
    omega
  have hPay (r : ℕ) (hr : 0<r) (hra : r≤A) :
      r*(A+B-r)-1 < ∑ o,g8RankDP0027 (g8ActualFibreSelections0134 (s:=S.card) part sel o) r :=
    g9_actual_singleton_pure_dp_margin1207 part sel A B t D r ht hr hra hA hAB
      hSize hArea hDem hWidth hMass
  have hOpen := g9_ordinary_actual_raw_open_of_book1207 (K:=ℂ) (I:=Fin A) (J:=Fin B) part sel
    (by simpa only [Fintype.card_fin] using hPay)
  intro hTarget hStar
  exact g9_native_ordinary_physical_hlocal1207 hR hc (by omega : 1≤a)
    (by omega : 1≤b) p star target chosen hTarget hStar hOpen

end
end RectangularH3.ThirdG9
