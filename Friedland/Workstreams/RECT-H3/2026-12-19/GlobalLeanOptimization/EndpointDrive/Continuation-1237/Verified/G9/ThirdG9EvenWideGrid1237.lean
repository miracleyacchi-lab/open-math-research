import ThirdG9EvenWideAllSchedule1237
import ThirdG9OriginalGridReadback0857

namespace RectangularH3.ThirdG9
noncomputable section

/-- Close the pure wide even-cost branch using one native schedule.
The local certificates are combined on the same raw coordinate ring,
then read back into the original weighted specialization. -/
theorem g9_even_wide_grid1237 {a b c R u q v t L : ℕ}
    (hR : R=u+(t-q)+v*t) (hc : c=u+1+v)
    (ht : 6≤t) (hq : 1≤q) (hqt : q≤t-2) (hv : (L-t+1)/2≤v)
    (ha : 2*t+1≤a) (hab : a≤b) (htR : t≤R)
    (hL : L+2=a+b) (hFour : 4*t≤L)
    (hGap : R+t*(L-t+1)=a*b) (hCritical : a*b*c≤R*(L+c))
    (hEven : ((t-1)*(L-t))%2=0) :
    GridSpan a b c R := by
  classical
  let own := g9NativePhysicalOwners0331 hR hc
  let key := g9NativeChronologicalKey0453 hR
  let J := G9NativeOrderedEdges1034 own key
  let picks : J → G9WeightedPick2342
      (fun i => Pi.single (own i) 1) (fun i => (key i).val) :=
    g9_native_weighted_pick1034 own key
  obtain ⟨assigned,star,target,_,_,_,hsel,hcover,hLocal⟩ :=
    g9_even_wide_all_schedule1237 hR hc ht hq hqt hv ha hab htR hL hFour hGap hCritical hEven
  exact g9_grid_of_literal_original_locals0857 own (g9LiteralMaskedExtra0857 target)
    (fun i => (key i).val) picks (g9LiteralBinReceivers0857 id)
    (fun _ => Subtype.val) hsel hcover hLocal

end
end RectangularH3.ThirdG9
