import ThirdG9EvenWideGrid1237

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
noncomputable section

/-- The exact-divisible wide branch has no shortened special donor.
Use the original physical special slot as a full t-owner, with
zero Step A payment, retaining the exact Step B stock. -/
theorem g9_even_full_roster_grid0615 {a b c R u v t L : ℕ}
    (hR : R=u+t+v*t) (hc : c=u+1+v)
    (ht : 6≤t) (ha : 2*t+1≤a) (hab : a≤b) (htR : t≤R)
    (hL : L+2=a+b) (hFour : 4*t≤L)
    (hGap : R+t*(L-t+1)=a*b) (hCritical : a*b*c≤R*(L+c))
    (hEven : ((t-1)*(L-t))%2=0) : GridSpan a b c R := by
  classical
  let own := g9NativePhysicalOwners0331 hR hc
  let key := g9NativeChronologicalKey0453 hR
  let J := G9NativeOrderedEdges1034 own key
  let picks : J → G9WeightedPick2342
      (fun i => Pi.single (own i) 1) (fun i => (key i).val) :=
    g9_native_weighted_pick1034 own key
  let l := fun e : J => (picks e).earlier
  let k := fun e : J => (picks e).later
  let rev := fun e : J => (picks e).reverse
  let P := g9NativeSpecialReceiver0922 hc
  have hR0 : R=u+(t-0)+v*t := by simpa using hR
  obtain ⟨assigned,star,target,hStar,hTotal,hAssign,hDon,_hPaid,hSel,hCover,hNative⟩ :=
    g9_even_concrete_native_provenance1237 (q:=0) hR0 hc (by omega)
      (by omega) (by omega) (by omega) htR hL hFour hGap hCritical hEven
      l k rev (fun _ => 0) (by intro d; omega) none
      (fun _ _ => Or.inl rfl) (by simp)
  have hL' : (L:ℤ)=(a:ℤ)+b-2 := by omega
  have hGap' : (R:ℤ)+(t:ℤ)*((L:ℤ)-t+1)=(a:ℤ)*b := by
    have h := congrArg (fun x : ℕ => (x:ℤ)) hGap
    push_cast [Nat.cast_sub (by omega : t≤L)] at h
    exact h
  have hZ := g9_actual_special_budget0245 (a:ℤ) (b:ℤ) (L:ℤ) (t:ℤ) 0 (R:ℤ) hL' hGap'
  have hEq : (R:ℤ)-t=((a:ℤ)-t)*((b:ℤ)-t) := by simpa using hZ
  have hEqN : R-t=(a-t)*(b-t) := by
    have he : ((R-t:ℕ):ℤ)=(((a-t)*(b-t):ℕ):ℤ) := by
      push_cast [Nat.cast_sub htR,Nat.cast_sub (by omega : t≤a),Nat.cast_sub (by omega : t≤b)]
      exact hEq
    exact_mod_cast he
  have hr : R=t+(a-t)*(b-t) := by omega
  have hLocal : ∀ j : Fin c,
      ∃ p : G9SameOriginalRaw0412 a b R → ℂ,
        Function.Surjective ((g9OriginalRawBlock0453 own (g9LiteralMaskedExtra0857 target)
          l k rev (g9LiteralBinReceivers0857 id j)
          (Subtype.val : G9LiteralBinColumns0857 (a:=a) (b:=b) id own star l j →
            G9Col0412 a b c R J)).map (eval p)).mulVec := by
    intro j
    by_cases hj : u≤j.val
    swap
    · let p : Fin u := ⟨j.val, by omega⟩
      have hEqJ : g9NativeSingletonReceiver0922 hc p=j := Fin.ext rfl
      have hBin : g9LiteralBinReceivers0857 id j={j} := by
        ext i
        simp [g9LiteralBinReceivers0857]
      rw [hBin,←hEqJ]
      exact g9_native_ordinary_paid_hlocal1207 hR hc (by omega) (by omega) ha hab hL
        (by omega) hGap hEven p star target (assigned p) (hDon p) (hTotal p)
        (fun i hi => (hAssign p i).mp hi) (fun i hi => (hStar i _ (by rw [hi]; simp)).1)
    by_cases hjP : j=P
    · subst j
      let sp : Fin t ↪ Fin R :=
        ⟨g9NativeSpecialLabel0945 hR, by
          intro x y he
          unfold g9NativeSpecialLabel0945 at he
          exact Sum.inl.inj (Sum.inr.inj ((g9NativeMarkEquiv0331 u t v t R hR).injective he))⟩
      have hOwn : ∀ i, own (sp i)=P := fun i => (g9_native_special_stock_label0945 hR hc i).1
      have hBin : g9LiteralBinReceivers0857 id P={P} := by
        ext i
        simp [g9LiteralBinReceivers0857]
      exact g9_full_owner_native_bin_hlocal0922 id own star target l k rev P sp hBin hOwn
        (by omega) (by omega) hr
    · have hupper := j.isLt
      have hj' : u<j.val := by
        by_contra h
        apply hjP
        apply Fin.ext
        change j.val=u
        omega
      let d : Fin v := ⟨j.val-u-1,by omega⟩
      have he : g9_native_t_donor0453 hc d=j := by
        apply Fin.ext
        change u+1+(j.val-u-1)=j.val
        omega
      have hNative' := hNative d
      dsimp only at hNative'
      rw [he] at hNative'
      exact hNative'
  exact g9_grid_of_literal_original_locals0857 own (g9LiteralMaskedExtra0857 target)
    (fun i => (key i).val) picks (g9LiteralBinReceivers0857 id)
    (fun _ => Subtype.val) hSel hCover hLocal

#print axioms g9_even_full_roster_grid0615
end
end RectangularH3.ThirdG9
