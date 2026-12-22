import ThirdG9StepBOddNativeTrace1012
import ThirdG9StepBOddCapacity1034
import ThirdG9StepBWidePayment1012

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

/-- The pure wider odd branch with an even number of ordinary receivers.
The original Step-A centres determine the paid native stock before
splitting all normal bins. This does not cover the final mixed bin. -/
theorem g9_odd_wide_normal_original_schedule1034
    {a b c R u q v t L : ℕ}
    (hR : R=u+(t-q)+v*t) (hc : c=u+1+v)
    (ht : 6≤t) (hq : 1≤q) (hqt : q≤t-2) (hv : (L-t+1)/2≤v)
    (hFour : 4*t≤L) (hGap : R+t*(L-t+1)=a*b) (hCritical : a*b*c≤R*(L+c))
    (hOdd : ((t-1)*(L-t))%2=1) (hu : u%2=0) :
    let own := g9NativePhysicalOwners0331 hR hc
    let wt := g9NativeTwoSizeWeight0945 hR hc
    let p := g9NativeSpecialReceiver0922 hc
    let S := Finset.univ.filter (fun j => own j ≠ p)
    let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
    let part := fun j : ℕ => if hj : j<S.card then own (ord ⟨j,hj⟩).val else p
    let H := (t-1)*(L-t)/2
    ∃ slot : G8OriginalStarPlacement0245 S.card part,
    let pay d := (g8_original_star_shape0245 part slot (g9_native_t_donor0453 hc d)).degree
    (∑ d,pay d)=(q*(L-2*t+q+1)+1)/2 ∧
    (∀ d, pay d<t) ∧ (∀ d, pay d=0 ∨ 3≤pay d) ∧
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
  let own := g9NativePhysicalOwners0331 hR hc
  let p := g9NativeSpecialReceiver0922 hc
  let S := Finset.univ.filter (fun j => own j ≠ p)
  let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
  let part := fun j : ℕ => if hj : j<S.card then own (ord ⟨j,hj⟩).val else p
  have hOld (d : Fin v) (i : Fin t) : g9_native_t_labels0453 hR d i∈S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change g9NativePhysicalOwners0331 hR hc (g9_native_t_labels0453 hR d i) ≠ p
    rw [g9_native_t_labels_owner0453]
    intro h
    have hh := congrArg Fin.val h
    change u+1+d.val=u at hh
    omega
  have hRead (x : Fin S.card) : part x.val=own (ord x).val := by simp [part,x.isLt]
  obtain ⟨slot,hPay,hClean,hSum,_⟩ :=
    g9_stepA_wide_native_payment1012 hR hc ht hFour hq hqt hv S hOld part hRead
  let pay d := (g8_original_star_shape0245 part slot (g9_native_t_donor0453 hc d)).degree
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
  exact ⟨slot,hSum,hPay,hClean,g9_odd_native_trace1012 hR hc (by omega) (by omega) (by omega)
    pay hPay hClean hBin hTotal⟩

end
end RectangularH3.ThirdG9
