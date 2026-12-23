import FourPairedRootBudget1550
namespace RectangularH3.Four.V24

/-- In q=1, V24 puts δ repeated roots into W. The prescribed final δ
coordinates and the preceding δ coordinates are disjoint and all lie
inside W since v≥2δ. -/
theorem paired_right_slots1550 {l v δ:ℕ} (hv:v≤l) (hCap:2*δ≤v) :
    ∃(J K:Fin δ↪Fin l),
      (∀s,(J s).val=l-δ+s.val) ∧
      (∀s,l-v≤(J s).val ∧ l-v≤(K s).val) ∧
      ∀s t,J s≠K t := by
  let j(s:Fin δ):Fin l:=⟨l-δ+s.val,by have:=s.isLt;omega⟩
  let k(s:Fin δ):Fin l:=⟨l-2*δ+s.val,by have:=s.isLt;omega⟩
  have hj:Function.Injective j:=by
    intro s t he
    have h:=congrArg Fin.val he
    change l-δ+s.val=l-δ+t.val at h
    exact Fin.ext (by omega)
  have hk:Function.Injective k:=by
    intro s t he
    have h:=congrArg Fin.val he
    change l-2*δ+s.val=l-2*δ+t.val at h
    exact Fin.ext (by omega)
  refine ⟨⟨j,hj⟩,⟨k,hk⟩,fun _=>rfl,?_,?_⟩
  · intro s
    change l-v≤l-δ+s.val ∧ l-v≤l-2*δ+s.val
    omega
  · intro s t he
    have h:=congrArg Fin.val he
    change l-δ+s.val=l-2*δ+t.val at h
    have:=t.isLt
    omega

#print axioms paired_right_slots1550
end RectangularH3.Four.V24
