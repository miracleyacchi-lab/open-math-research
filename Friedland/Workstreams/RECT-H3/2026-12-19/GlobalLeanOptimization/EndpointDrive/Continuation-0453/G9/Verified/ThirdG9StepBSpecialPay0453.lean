import ThirdG9StepBChronological0453

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

/-- The special receiver removes the z old labels of its own group,
not an unrelated z-element subset. -/
theorem g9_stepB_special_complement0453 {u z v t R c : ℕ}
    (hR : R=u+z+v*t) (hc : c=u+1+v) :
    let own := g9NativePhysicalOwners0331 (u:=u) (s:=z) (v:=v) (t:=t) hR hc
    let p : Fin c := ⟨u,by omega⟩
    (Finset.univ.filter (fun j => own j ≠ p)).card=R-z := by
  classical
  dsimp only
  let own := g9NativePhysicalOwners0331 (u:=u) (s:=z) (v:=v) (t:=t) hR hc
  let p : Fin c := ⟨u,by omega⟩
  let e := g9NativeMarkEquiv0331 u z v t R hR
  let es : Fin z ↪ Fin R :=
    ⟨fun j => e (.inr (.inl j)), fun _ _ he =>
      Sum.inl.inj (Sum.inr.inj (e.injective he))⟩
  have hEq : Finset.univ.filter (fun j => own j = p) = Finset.univ.map es := by
    ext j
    obtain ⟨m,rfl⟩ := e.surjective j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    cases m with
    | inl i =>
      have hno : own (e (.inl i)) ≠ p := by
        intro h
        have hh := congrArg Fin.val h
        change (g9NativeOwner0331 hc (e.symm (e (.inl i)))).val=u at hh
        rw [e.symm_apply_apply] at hh
        change i.val=u at hh
        have := i.isLt
        omega
      simp only [hno, false_iff, not_exists]
      intro j h
      have he := e.injective h
      cases he
    | inr q =>
      cases q with
      | inl j =>
        have hh : own (e (.inr (.inl j))) = p := by
          change g9NativeOwner0331 hc (e.symm (e (.inr (.inl j))))=p
          rw [e.symm_apply_apply]
          rfl
        exact ⟨fun _ => ⟨j,rfl⟩,fun _ => hh⟩
      | inr g =>
        obtain ⟨d,n⟩ := g
        have hno : own (e (.inr (.inr (d,n)))) ≠ p := by
          intro h
          have hh := congrArg Fin.val h
          change (g9NativeOwner0331 hc (e.symm (e (.inr (.inr (d,n)))))).val=u at hh
          rw [e.symm_apply_apply] at hh
          change u+1+d.val=u at hh
          omega
        simp only [hno, false_iff, not_exists]
        intro j h
        have he := e.injective h
        cases he
  have hcard := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin R)))
    (p:=fun j => own j = p)
  rw [hEq,Finset.card_map,Finset.card_univ,Fintype.card_fin,Finset.card_univ,Fintype.card_fin] at hcard
  change z+(Finset.univ.filter (fun j => own j ≠ p)).card=R at hcard
  exact Nat.eq_sub_of_add_eq (Nat.add_comm _ _ ▸ hcard)

/-- Mixed t=4 physical ledger supply: the reserved donor loses
its two literal last labels, and the other receiver loses its own
label. Skip exactly that t-donor, using the strict odd-width spare
budget, before choosing one original hPay placement for all ranks. -/
theorem g9_stepB_special_mixed_pay0453 {u v t q L R c a b : ℕ}
    (ht : t=4) (hq : 1≤q) (htq : q+2≤t)
    (hR : R=u+(t-q)+(v+1)*t) (hc : c=u+1+(v+1))
    (hbc : b<c) (hCritical : a*b*c≤R*(L+c))
    (hL : L+2=a+b) (hFour : 4*t≤L) (hA : 2*t+1≤a) (hAB : a≤b)
    (hGap : R+t*(L-t+1)=a*b)
    (hDodd : q*(L-2*t+q+1)%2=1)
    (hSizeI : Fintype.card I=a-(t-q)) (hSizeJ : Fintype.card J=b-(t-q))
    (bridge : Fin (v+1)) (partner : Fin u) :
    let own := g9NativePhysicalOwners0331 (u:=u) (s:=t-q) (v:=v+1) (t:=t) hR hc
    let p : Fin c := ⟨u,by omega⟩
    let i := g9_native_t_labels0453 hR bridge ⟨t-2,by omega⟩
    let k := g9_native_t_labels0453 hR bridge ⟨t-1,by omega⟩
    let beta := g9NativeMarkEquiv0331 u (t-q) (v+1) t R hR (.inl partner)
    let S := Finset.univ.filter (fun j => own j ≠ p)
    let U := g9OrdinaryWithoutBridge0027 S i beta k
    let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) U
    let part := fun j : ℕ => if hj : j<U.card then own (ord ⟨j,hj⟩).val else p
    ∃ slot : G8OriginalStarPlacement0245 U.card part,
      ∀ (r : ℕ), 0<r → r≤Fintype.card I →
      ∀ (M : Matrix I J K) (X : Fin U.card → I → K) (Y : Fin U.card → J → K),
        M.rank = r → G7OriginalDiagonal M X Y →
        G7OriginalBlockStar M part (g8_original_star_selector0245 part slot) X Y →
        ∀ (w : K), w≠0 → ∀ (row : Fin r ↪ I) (col : Fin r ↪ J) (cost : Fin U.card → ℕ),
          ((w • M).submatrix row col).det ≠ 0 →
          G8GuardedLedger2342 (w • M) row col part
            (g8_original_star_selector0245 part slot) X Y cost →
          r*(Fintype.card I+Fintype.card J-r)-1 < (∑ j, cost j)+min 4 (r+1) := by
  classical
  dsimp only
  let own := g9NativePhysicalOwners0331 (u:=u) (s:=t-q) (v:=v+1) (t:=t) hR hc
  let p : Fin c := ⟨u,by omega⟩
  let i := g9_native_t_labels0453 hR bridge ⟨t-2,by omega⟩
  let k := g9_native_t_labels0453 hR bridge ⟨t-1,by omega⟩
  let e := g9NativeMarkEquiv0331 u (t-q) (v+1) t R hR
  let beta := e (.inl partner)
  let S := Finset.univ.filter (fun j => own j ≠ p)
  let U := g9OrdinaryWithoutBridge0027 S i beta k
  let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) U
  let part := fun j : ℕ => if hj : j<U.card then own (ord ⟨j,hj⟩).val else p
  have hBeta : (own beta).val=partner.val := by
    change (g9NativeOwner0331 hc (e.symm (e (.inl partner)))).val=partner.val
    rw [e.symm_apply_apply]
    rfl
  have ⟨hCard,hEligibleOld⟩ := g9_stepB_mixed_original_eligible0453 hR hc (by omega) p
    (by exact le_rfl) bridge beta (by change (own beta).val≤u; omega) (by
      change own beta ≠ p
      intro he
      have he' := congrArg Fin.val he
      change (own beta).val=u at he'
      have := partner.isLt
      omega)
  have hComplement : S.card=R-(t-q) := g9_stepB_special_complement0453 hR hc
  have hS : U.card=R-(t-q)-3 := by
    change U.card=S.card-3 at hCard
    rw [hCard,hComplement]
  let donor := bridge.succAboveEmb.trans (g9_native_t_donor0453 hc)
  let ordOld := (U.orderIsoOfFin rfl).toEquiv
  let partOld := fun j : ℕ => if hj : j<U.card then own (ordOld ⟨j,hj⟩).val else p
  have hReadOld (j : Fin U.card) : partOld j.val = own (ordOld j).val := by
    simp [partOld,j.isLt]
  have hReadNew (j : Fin U.card) : part j.val = own (ord j).val := by
    simp [part,j.isLt]
  have hEligible (d : Fin v) : t ≤ g8LiteralFibreLength0245 U.card part (donor d) := by
    rw [←g9_retained_fibre_reorder0453 U ordOld ord own partOld part hReadOld hReadNew]
    exact hEligibleOld d
  have hCL : L+4≤2*c := by omega
  have hOddL : L%2=1 := by
    rcases (show q=1 ∨ q=2 by omega) with h1|h2
    · rw [h1,ht] at hDodd
      omega
    · rw [h2] at hDodd
      omega
  have hUL : u*L≤t*c := by
    have hc' : 4*(c:ℤ)=(R:ℤ)+3*u+q := by
      have hn : 4*c=R+3*u+q := by
        rw [ht] at hR
        simp only [Nat.mul_comm (v+1) 4,Nat.mul_add] at hR
        omega
      exact_mod_cast hn
    have he' : (a:ℤ)*b=(R:ℤ)+4*((L:ℤ)-3) := by
      have hn : a*b=R+4*(L-3) := by rw [ht] at hGap; omega
      have hz := congrArg (fun n : ℕ => (n:ℤ)) hn
      push_cast [Nat.cast_sub (by omega : 3≤L)] at hz
      exact hz
    have hcrit : (a:ℤ)*b*c≤(R:ℤ)*((L:ℤ)+c) := by exact_mod_cast hCritical
    have h1 := congrArg (fun x : ℤ => x*(L:ℤ)) hc'
    have h2 := congrArg (fun x : ℤ => x*(c:ℤ)) he'
    have hn : 0≤(q:ℤ)*L := by positivity
    have hu : (u:ℤ)*L≤4*(c:ℤ) := by nlinarith only [hcrit,h1,h2,hn]
    rw [ht]
    exact_mod_cast hu
  have hv : (L-t+1)/2≤v := by
    have hh := g9_stepB_mixed_spare0453 u (v+1) t L c hc hCL hUL hFour hOddL
    omega
  have hN : t-q+3≤R := by
    have hh : t≤(v+1)*t := Nat.le_mul_of_pos_left _ (by omega)
    omega
  exact g9_small_native_slots_pay0412 (K:=K) part a b t L q R v donor true hFour hL hA hAB
    hGap (Or.inl ht) hq htq hSizeI hSizeJ hS hN hEligible hv (by omega) (fun _ => hDodd)

end
end RectangularH3.ThirdG9
