import ThirdG9StepBOddBins0857
import ThirdG9StepBEvenNativeStock0945

namespace RectangularH3.ThirdG9
noncomputable section

/-- No mark of the incoming bridge donor can be selected in its recipient
bin: all selectable marks of that owner belong to the very same trimmed
stock, which was sequestered in the distinct source bin. This is stronger
than merely excluding the two bridge endpoints; it is the condition needed
to delete both labels from the actual chronological fibre without losing
any ordinary oriented tests or changing their budget. -/
theorem g9_odd_incoming_donor_free1300 {u s v t R c m : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ht : 0<t) (hm : 2≤m)
    (pay : Fin v → ℕ) (bin : Fin m → Finset (Fin R)) (reserve : Fin m → Fin v)
    (hSep : Pairwise (fun j k => Disjoint (bin j) (bin k)))
    (hRes : ∀ i, g9NativeDonorStock0922 hR ht (reserve i) (pay (reserve i)) ⊆ bin i)
    (hUnion : ∀ i, bin i ⊆ g9DonorUnion0922
       (g9NativeSpecialStock0945 hR ::
          (List.finRange v).map (fun d => g9NativeDonorStock0922 hR ht d (pay d))))
    (j : Fin m) (x : Fin R) (hx : x∈bin j) :
    g9NativePhysicalOwners0331 hR hc x ≠
      g9_native_t_donor0453 hc (reserve (g9OddBridgeSource0857 j)) := by
  classical
  let i := g9OddBridgeSource0857 j
  let d := reserve i
  intro he
  obtain ⟨B,hB,hxB⟩ := (g9_mem_donor_union_iff0945 _ _).mp (hUnion j hx)
  rcases List.mem_cons.mp hB with hb|hb
  · subst B
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hxB
    rw [(g9_native_special_stock_label0945 hR hc l).1] at he
    have hn := congrArg Fin.val he
    change u=u+1+d.val at hn
    omega
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hb
    have heo := g9_native_stock_owner0945 hR hc ht e (pay e) x hxB
    have hn := congrArg Fin.val (heo.symm.trans he)
    change u+1+e.val=u+1+d.val at hn
    have hed : e=d := Fin.ext (by omega)
    subst e
    exact Finset.disjoint_left.mp
      (hSep (g9_odd_bridge_source_other0857 hm j)) (hRes i hxB) hx

end
end RectangularH3.ThirdG9
