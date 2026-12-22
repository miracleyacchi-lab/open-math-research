import ThirdG9StepBOddNativeTrace1012
import ThirdG9StepBOddCapacity1034
import ThirdG9StepBWidePayment1012

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

/-- Actual native odd bins extending a fixed Step A payment. In the consumer the payment is read from the very slot giving the special raw certificate. -/
theorem g9_odd_paid_trace1444
    {a b c R u q v t L : ℕ}
    (hR : R=u+(t-q)+v*t) (hc : c=u+1+v)
    (ht : 6≤t) (hq : 1≤q) (hqt : q≤t-2)
    (hFour : 4*t≤L) (hGap : R+t*(L-t+1)=a*b) (hCritical : a*b*c≤R*(L+c))
    (hOdd : ((t-1)*(L-t))%2=1) (hu : u%2=0)
    (pay : Fin v → ℕ) (hPay : ∀ d, pay d<t) (hClean : ∀ d, pay d=0 ∨ 3≤pay d)
    (hSum : (∑ d,pay d)=(q*(L-2*t+q+1)+1)/2) :
    let wt := g9NativeTwoSizeWeight0945 hR hc
    let H := (t-1)*(L-t)/2
    ∃ bin : Fin (u/2) → Finset (Fin R), ∃ reserve seed : Fin (u/2) → Fin v,
      Pairwise (fun i j => Disjoint (bin i) (bin j)) ∧
      Function.Injective reserve ∧ Function.Injective seed ∧
      (∀ i j, reserve i≠seed j) ∧
      (∀ i, (∑ j∈bin i,wt j)=H+H+1) ∧
      (∀ i, bin i ⊆ g9DonorUnion0922
        (g9NativeSpecialStock0945 hR ::
          (List.finRange v).map (fun d => g9NativeDonorStock0922 hR (by omega) d (pay d)))) ∧
      (∀ i, g9NativeDonorStock0922 hR (by omega) (reserve i) (pay (reserve i)) ⊆ bin i ∧
            g9NativeDonorStock0922 hR (by omega) (seed i) (pay (seed i)) ⊆ bin i) ∧
      ∃ left right : Fin (u/2) → Finset (Fin R),
        ∀ i, let bridge := g9NativeWeightLabel0922 hR (by omega) (reserve i) 1
        bridge∈bin i ∧ wt bridge=1 ∧
        Disjoint (left i) (right i) ∧ left i∪right i=(bin i).erase bridge ∧
        (∑ j∈left i,wt j)=H ∧ (∑ j∈right i,wt j)=H := by
  classical
  dsimp only
  let T := t*(t-1)/2
  let D := (t-1)*(L-t)
  let H := D/2
  have hT : 2*T=t*(t-1) := by
    dsimp [T]
    rw [←Finset.sum_range_id,←Finset.sum_range_id_mul_two t,Nat.mul_comm]
  have hRoom : 3*(t*(t-1))≤D := by
    dsimp [D]
    rw [←Nat.mul_assoc,Nat.mul_comm (t-1)]
    exact Nat.mul_le_mul_right _ (by omega)
  have hBin : 5*T≤H+H+1 := by
    change D%2=1 at hOdd
    dsimp [H]
    omega
  have hTotal := g9_odd_normal_total_capacity1034 (by omega) (by omega)
    hFour hR hc hGap hCritical hOdd hu
  change (u/2)*(H+H+1)+(q*(L-2*t+q+1)+1)/2≤v*T+(t-q)*(t-q-1)/2 at hTotal
  rw [←hSum] at hTotal
  exact g9_odd_native_trace1012 hR hc (by omega) (by omega) (by omega)
    pay hPay hClean hBin hTotal

end
end RectangularH3.ThirdG9
