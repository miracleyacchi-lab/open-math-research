import G29LeadingPermutedReadback

namespace RectangularH3.External.G29
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem leading_strip_read (k : Fin 2) (i : Fin 1103)
    {p q n : Nat} (hb : 46*p+q+n ≤ 1103) (hp : p < 24) (hq : q+n ≤ 46)
    (j : Fin n) :
    leadingNatEntry01 k i ⟨46*p+q+j.val,by omega⟩ =
      let xy := fastPointPair01 k.val (pivotRowPerm01 k i).val
      ((crossXNat01 k.val xy.1)[p]!*(crossYNat01 k.val xy.2)[q+j.val]!)%1009 := by
  let u : Fin 24 := ⟨p,hp⟩
  let v : Fin 46 := ⟨q+j.val,by omega⟩
  have he : ordinaryCoords01 (u,v) = (⟨46*p+q+j.val,by omega⟩ : Fin 1103).castSucc := by
    apply Fin.ext
    change (q+j.val)+46*p = 46*p+q+j.val
    omega
  unfold leadingNatEntry01 ordinaryNatEntry01
  rw [← he, Equiv.symm_apply_apply]
  rfl

#print axioms leading_strip_read
end
end RectangularH3.External.G29
