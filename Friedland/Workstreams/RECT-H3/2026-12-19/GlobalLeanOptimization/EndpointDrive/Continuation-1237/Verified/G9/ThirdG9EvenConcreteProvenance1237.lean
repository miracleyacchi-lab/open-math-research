import ThirdG9StepBEvenNativeStock0945
import ThirdG9StepBPaymentLedger0945
import ThirdG9EvenFullProvenance1237
import ThirdG9StepBTotalBudget0922

namespace RectangularH3.ThirdG9
open MvPolynomial
open scoped BigOperators
noncomputable section

/-- Even native allocation with the actual inventory constructed, not
assumed. The Step A input is only the degree ledger and its unique
possible exceptional t-donor. Its original paid centers are literal. -/
theorem g9_even_concrete_native_provenance1237 {J : Type*} [Fintype J]
    {a b c R u q v t L : ℕ}
    (hR : R=u+(t-q)+v*t) (hc : c=u+1+v)
    (ht : 4≤t) (hq : q+2≤t)
    (ha : t≤a) (hb : t≤b) (htR : t≤R)
    (hL : L+2=a+b) (hFour : 4*t≤L)
    (hGap : R+t*(L-t+1)=a*b) (hCritical : a*b*c≤R*(L+c))
    (hEven : ((t-1)*(L-t))%2=0)
    (l k : J → Fin R) (rev : J → Bool)
    (pay : Fin v → ℕ) (hPay : ∀ d, pay d<t)
    (exc : Option (Fin v)) (hExc : ∀ d, exc≠some d → pay d=0 ∨ 3≤pay d)
    (hPaid : (∑ d,pay d)=(q*(L-2*t+q+1)+1)/2) :
    let own := g9NativePhysicalOwners0331 hR hc
    let wt := g9NativeTwoSizeWeight0945 hR hc
    let paid := (Finset.univ.filter (fun d => 0<pay d)).image
      (fun d => g9NativeWeightLabel0922 hR (by omega) d (pay d))
    ∃ assigned : Fin u → Finset (Fin R),
    ∃ star : Fin R → Option (Fin c), ∃ target : Fin R → Finset (Fin c),
      (∀ i j, j∈target i → star i=some j ∧ own i≠j) ∧
      (∀ p, (∑ j∈assigned p, wt j)=(t-1)*(L-t)/2) ∧
      (∀ p i, i∈assigned p ↔ target i={g9NativeSingletonReceiver0922 hc p}) ∧
      (∀ p i, i∈assigned p → u≤(own i).val) ∧
      (∀ i, i∈paid ↔ target i={g9NativeSpecialReceiver0922 hc}) ∧
      (∀ j (x : G9LiteralBinColumns0857 (a:=a) (b:=b) id own star l j),
        g9LiteralColumnInside0412 (g9LiteralBinReceivers0857 id j) own
          (g9LiteralMaskedExtra0857 target) l x.val) ∧
      (∀ j : Fin c, ∃ p, j∈g9LiteralBinReceivers0857 id p) ∧
      (∀ d : Fin v,
        let p := g9_native_t_donor0453 hc d
        ∃ x : G9SameOriginalRaw0412 a b R → ℂ,
          Function.Surjective ((g9OriginalRawBlock0453 own (g9LiteralMaskedExtra0857 target)
            l k rev (g9LiteralBinReceivers0857 id p)
            (Subtype.val : G9LiteralBinColumns0857 id own star l p → G9Col0412 a b c R J)).map (eval x)).mulVec) := by
  classical
  dsimp only
  let H := (t-1)*(L-t)/2
  let T := t*(t-1)/2
  let Hs := (q*(L-2*t+q+1)+1)/2
  let B (d : Fin v) := g9NativeDonorStock0922 hR (by omega) d (pay d)
  let paid := (Finset.univ.filter (fun d => 0<pay d)).image
    (fun d => g9NativeWeightLabel0922 hR (by omega) d (pay d))
  let S := g9NativeSpecialStock0945 hR
  let carry := exc.elim ∅ B
  let bs := S :: ((List.finRange v).map (fun d => if exc=some d then ∅ else B d))
  let wt := g9NativeTwoSizeWeight0945 hR hc
  have h := g9_even_native_stock0945 hR hc (by omega) (by omega) (by omega) pay hPay exc hExc
  obtain ⟨hPair,hFull,hCap,hCarry,hd,hStock,hMass,hOwners⟩ := h
  have hp := g9_native_paid_centers_ledger0945 hR hc (by omega) pay hPay
  obtain ⟨hSpecial,hSpecialDonors,hDis⟩ := hp
  have hTotal : u*H≤∑ j∈carry∪g9DonorUnion0922 bs,wt j := by
    have hBudget := g9_even_total_capacity0922 (by omega) (by omega) hFour hR hc hGap hCritical hEven
    change u*H+Hs≤v*T+(t-q)*(t-q-1)/2 at hBudget
    change (∑ j∈carry∪g9DonorUnion0922 bs,wt j)+(∑ d,pay d)=
      v*T+(t-q)*(t-q-1)/2 at hMass
    change (∑ d,pay d)=Hs at hPaid
    omega
  have hSep : Disjoint paid (carry∪g9DonorUnion0922 bs) := by
    change carry∪g9DonorUnion0922 bs=S∪g9DonorUnion0922 ((List.finRange v).map B) at hStock
    rw [hStock]
    exact hDis.mono_right (by intro j hj; rwa [Finset.union_comm] at hj)
  have hH : T≤H := by
    dsimp [T,H]
    apply Nat.div_le_div_right
    rw [Nat.mul_comm t]
    exact Nat.mul_le_mul_left _ (by omega)
  exact g9_even_schedule_full_owner_provenance1237 hR hc ha hb (by omega) htR hL hGap l k rev wt
    T H Hs hH paid carry bs hPair hFull hCap hCarry hd hTotal
    (hSpecial.trans hPaid) hSep hOwners hSpecialDonors

end
end RectangularH3.ThirdG9
