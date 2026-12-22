import ThirdG9EvenAllocationProvenance1237
import ThirdG9StepBEvenAllocation0922
import ThirdG9FullOwnerNativeBin0922
import ThirdG9NativeOwnerRoster0453

namespace RectangularH3.ThirdG9
noncomputable section
open Matrix MvPolynomial
open scoped BigOperators

/-- All exact physical columns and full owners of the even schedule
already satisfy hsel/hcover and full-owner hLocal on the very same
star/target data. Ordinary singleton and special-source rank are
deliberately not inferred from the full-owner witnesses. -/
theorem g9_even_schedule_full_owner_provenance1237 {S : Type*} [Fintype S]
    {a b c R u z v t L : ℕ}
    (hR : R=u+z+v*t) (hc : c=u+1+v)
    (ha : t≤a) (hb : t≤b) (htL : t≤L) (htR : t≤R)
    (hL : L+2=a+b) (hGap : R+t*(L-t+1)=a*b)
    (l k : S → Fin R) (rev : S → Bool)
    (wt : Fin R → ℕ) (cap H Hs : ℕ) (hH : cap≤H)
    (special carry : Finset (Fin R)) (bs : List (Finset (Fin R)))
    (hPair : bs.Pairwise Disjoint)
    (hFull : ∀ b∈bs, G9CompleteStarSums0857 wt b)
    (hCap : ∀ b∈bs, ∑ j ∈ b, wt j ≤ cap)
    (hCarry : (∑ j ∈ carry, wt j)≤cap) (hd : Disjoint carry (g9DonorUnion0922 bs))
    (hTotal : u*H≤∑ j ∈ carry ∪ g9DonorUnion0922 bs, wt j)
    (hSpecial : (∑ j ∈ special, wt j)=Hs)
    (hDis : Disjoint special (carry ∪ g9DonorUnion0922 bs)) :
    let own := g9NativePhysicalOwners0331 hR hc
    ∀ (_hDonors : ∀ i∈carry∪g9DonorUnion0922 bs, u≤(own i).val)
      (_hSpecialDonors : ∀ i∈special, u<(own i).val),
    ∃ assigned : Fin u → Finset (Fin R),
    ∃ star : Fin R → Option (Fin c), ∃ target : Fin R → Finset (Fin c),
      (∀ i j, j∈target i → star i=some j ∧ own i≠j) ∧
      (∀ p, (∑ j∈assigned p, wt j)=H) ∧
      (∀ p i, i∈assigned p ↔ target i={g9NativeSingletonReceiver0922 hc p}) ∧
      (∀ p i, i∈assigned p → u≤(own i).val) ∧
      (∀ i, i∈special ↔ target i={g9NativeSpecialReceiver0922 hc}) ∧
      (∀ j (q : G9LiteralBinColumns0857 (a:=a) (b:=b) id own star l j),
        g9LiteralColumnInside0412 (g9LiteralBinReceivers0857 id j) own
          (g9LiteralMaskedExtra0857 target) l q.val) ∧
      (∀ j : Fin c, ∃ p, j∈g9LiteralBinReceivers0857 id p) ∧
      (∀ d : Fin v,
        let p := g9_native_t_donor0453 hc d
        ∃ x : G9SameOriginalRaw0412 a b R → ℂ,
          Function.Surjective ((g9OriginalRawBlock0453 own (g9LiteralMaskedExtra0857 target)
            l k rev (g9LiteralBinReceivers0857 id p)
            (Subtype.val : G9LiteralBinColumns0857 id own star l p → G9Col0412 a b c R S)).map (eval x)).mulVec) := by
  classical
  dsimp only
  let own := g9NativePhysicalOwners0331 hR hc
  intro hDonors hSpecialDonors
  have hL' : (L:ℤ)=(a:ℤ)+b-2 := by omega
  have hGap' : (R:ℤ)+(t:ℤ)*((L:ℤ)-t+1)=(a:ℤ)*b := by
    have h := congrArg (fun x : ℕ => (x:ℤ)) hGap
    push_cast [Nat.cast_sub htL] at h
    exact h
  have hh := g9_actual_special_budget0245 (a:ℤ) (b:ℤ) (L:ℤ) (t:ℤ) 0 (R:ℤ) hL' hGap'
  have hEq : (R:ℤ)-t=((a:ℤ)-t)*((b:ℤ)-t) := by simpa using hh
  have hEqN : R-t=(a-t)*(b-t) := by
    have he : ((R-t:ℕ):ℤ)=(((a-t)*(b-t):ℕ):ℤ) := by
      push_cast [Nat.cast_sub htR,Nat.cast_sub ha,Nat.cast_sub hb]
      exact hEq
    exact_mod_cast he
  have hr : R=t+(a-t)*(b-t) := by omega
  obtain ⟨assigned,star,target,ht,hMass,hLabel,hSp,hDon,_⟩ :=
    g9_even_allocation_with_donor_provenance1237 hc own wt cap H Hs hH special carry bs
      hPair hFull hCap hCarry hd hTotal hSpecial hDis hDonors hSpecialDonors
  refine ⟨assigned,star,target,ht,hMass,hLabel,hDon,hSp,?_,g9_literal_bin_hcover0857 id,?_⟩
  · intro j q
    exact g9_literal_masked_bin_hsel0857 id own star target (fun i j h => (ht i j h).1) l j q
  · intro d
    let p : Fin c := g9_native_t_donor0453 hc d
    have hD : g9LiteralBinReceivers0857 id p = {p} := by
      ext j
      simp [g9LiteralBinReceivers0857]
    exact g9_full_owner_native_bin_hlocal0922 id own star target l k rev p
      (g9_native_t_labels0453 hR d) hD (g9_native_t_labels_owner0453 hR hc d) ha hb hr

end
end RectangularH3.ThirdG9
