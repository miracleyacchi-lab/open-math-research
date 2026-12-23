import FourPairedTail1550
namespace RectangularH3.Four.V24
noncomputable section

private theorem pairedW_ext1716 {l v:ℕ}
    (a b:Σ j:Fin l,Fin (if j.val<l-v then 0 else 1)) (h:a.1=b.1) : a=b := by
  obtain ⟨i,u⟩:=a
  obtain ⟨j,w⟩:=b
  change i=j at h
  subst j
  have hu:u.val< (if i.val<l-v then 0 else 1):=u.isLt
  have hw:w.val< (if i.val<l-v then 0 else 1):=w.isLt
  have he:u=w:=Fin.ext (by split_ifs at hu hw <;> omega)
  subst w
  rfl

/-- The actual right-factor root labels are exactly the final v coordinates.
No zero-width coordinate contributes a spurious root. -/
def pairedWEquiv1716 {l v:ℕ} (hv:v≤l) :
    (Σ j:Fin l,Fin (if j.val<l-v then 0 else 1)) ≃ Fin v where
  toFun a := ⟨a.1.val-(l-v),by
    have h:=a.2.isLt
    split_ifs at h with hh
    · omega
    · have := a.1.isLt;omega⟩
  invFun i := ⟨pairedTailIndex1550 hv i,⟨0,by
    have h:(pairedTailIndex1550 hv i).val=l-v+i.val:=rfl
    simp [show ¬(pairedTailIndex1550 hv i).val<l-v by omega]⟩⟩
  left_inv a := by
    have ha:=a.2.isLt
    have hna:¬a.1.val<l-v:=by
      intro h
      have hz:(if a.1.val<l-v then 0 else 1)=0:=if_pos h
      omega
    apply pairedW_ext1716
    apply Fin.ext
    change l-v+(a.1.val-(l-v))=a.1.val
    omega
  right_inv i := by
    apply Fin.ext
    change l-v+i.val-(l-v)=i.val
    omega

theorem paired_W_coord1716 {l v:ℕ} (hv:v≤l) (a:Σ j:Fin l,Fin (if j.val<l-v then 0 else 1)) :
    a.1=pairedTailIndex1550 hv (pairedWEquiv1716 hv a) := by
  exact (congrArg Sigma.fst ((pairedWEquiv1716 hv).symm_apply_apply a)).symm

theorem paired_W_inverse_coord1716 {l v:ℕ} (hv:v≤l) (a:Fin v):
    ((pairedWEquiv1716 hv).symm a).1=pairedTailIndex1550 hv a := rfl

#print axioms pairedWEquiv1716
#print axioms paired_W_coord1716
#print axioms paired_W_inverse_coord1716
end
end RectangularH3.Four.V24
