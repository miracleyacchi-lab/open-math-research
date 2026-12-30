import QRBlockLayoutLabelsV4_2039
namespace RectangularH3.FAOriginalQR2039
open scoped BigOperators
noncomputable section
variable {a b r k u : ℕ} (L : QRLayout2039 a b r k u)
/-- The local actual coordinate of a width-n block. In a marked block
    column zero is the true fixed marked B coordinate, all other columns
    are its free labels; in an unmarked block every column is free. -/
def qrLocalCol2039 (i : QRBlock k u) (j : Fin (L.width i)) : Fin b :=
  match i,j with
  | .inl h,j =>
      if hj : j.val = 0 then qrAxisBE2039 L (.inl h)
      else qrAxisBE2039 L (.inr ((qrBFreeE2039 L).symm
        ⟨.inl h, ⟨j.val-1, by have hj' := j.isLt; simp only [qrMarked2039]; omega⟩⟩))
  | .inr h,j => qrAxisBE2039 L (.inr ((qrBFreeE2039 L).symm
      ⟨.inr h, ⟨j.val, by change j.val < L.width (.inr h); exact j.isLt⟩⟩))

theorem qrLocalCol_block2039 (i : QRBlock k u) (j : Fin (L.width i)) :
    qrBlockB2039 L (qrLocalCol2039 L i j) = i := by
  rcases i with h|h
  · by_cases hj:j.val=0 <;> simp [qrLocalCol2039, hj, qrBlockB2039]
  · simp [qrLocalCol2039, qrBlockB2039]

/-- Every actual B coordinate belongs to exactly one local physical
    column; the equivalence is the original marked+free split. -/
theorem qrLocalCol_inj2039 (i : QRBlock k u) :
    Function.Injective (qrLocalCol2039 L i) := by
  intro x y h
  have h0 := congrArg (qrAxisBE2039 L).symm h
  clear h
  rcases i with i|i
  · by_cases hx:x.val=0 <;> by_cases hy:y.val=0
    · exact Fin.ext (hx.trans hy.symm)
    · simp [qrLocalCol2039,hx,hy] at h0
    · simp [qrLocalCol2039,hx,hy] at h0
    · have he:((qrBFreeE2039 L).symm
          ⟨Sum.inl i,⟨x.val-1,by have ht:=x.isLt; simp [qrMarked2039]; omega⟩⟩)=
        ((qrBFreeE2039 L).symm
          ⟨Sum.inl i,⟨y.val-1,by have ht:=y.isLt; simp [qrMarked2039]; omega⟩⟩):=by
        simpa [qrLocalCol2039,hx,hy] using h0
      have v:=congrArg (fun z:qrBLabels2039 L=>z.2.val) ((qrBFreeE2039 L).symm.injective he)
      change x.val-1=y.val-1 at v
      apply Fin.ext
      omega
  · have he:((qrBFreeE2039 L).symm
        ⟨Sum.inr i,⟨x.val,by change x.val < L.width (.inr i); exact x.isLt⟩⟩)=
      ((qrBFreeE2039 L).symm
        ⟨Sum.inr i,⟨y.val,by change y.val < L.width (.inr i); exact y.isLt⟩⟩):=by
      simpa [qrLocalCol2039] using h0
    exact Fin.ext (congrArg (fun z:qrBLabels2039 L=>z.2.val) ((qrBFreeE2039 L).symm.injective he))

theorem qrLocalCol_surj2039 (i : QRBlock k u) :
    ∀ z:Fin b,qrBlockB2039 L z=i→∃j:Fin (L.width i),qrLocalCol2039 L i j=z := by
  intro z hz
  obtain ⟨w,rfl⟩:∃w:Fin k⊕Fin (b-k),qrAxisBE2039 L w=z:=(qrAxisBE2039 L).surjective z
  rcases w with h|v
  · rw [qrBlockB_mark2039] at hz
    subst i
    refine ⟨⟨0,L.width_pos (.inl h)⟩,?_⟩
    simp [qrLocalCol2039]
  · rw [qrBlockB_free2039] at hz
    obtain ⟨⟨i',n⟩,hv⟩:∃w:qrBLabels2039 L, (qrBFreeE2039 L).symm w=v:=
      (qrBFreeE2039 L).symm.surjective v
    have e:qrBFreeE2039 L v=⟨i',n⟩:=by rw [←hv,Equiv.apply_symm_apply]
    rw [e] at hz
    change i'=i at hz
    subst i'
    rcases i with h|h
    · let j:Fin (L.width (.inl h)):=⟨n.val+1,by
        have hn:=n.isLt
        simp only [qrMarked2039] at hn
        omega⟩
      refine ⟨j,?_⟩
      have nz:j.val≠0:=by simp [j]
      simp only [qrLocalCol2039,dif_neg nz]
      apply congrArg (qrAxisBE2039 L)
      congr 1
    · let j:Fin (L.width (.inr h)):=⟨n.val,by simpa [qrMarked2039] using n.isLt⟩
      refine ⟨j,?_⟩
      simpa [qrLocalCol2039,j] using congrArg (fun x=>qrAxisBE2039 L (.inr x)) hv

noncomputable def qrLocalColE2039 (i:QRBlock k u):
    Fin (L.width i)≃{z:Fin b // qrBlockB2039 L z=i}:=
  Equiv.ofBijective (fun j=>⟨qrLocalCol2039 L i j,qrLocalCol_block2039 L i j⟩)
    ⟨fun _ _ h=>qrLocalCol_inj2039 L i (congrArg Subtype.val h),
     fun z=>by
       obtain ⟨j,h⟩:=qrLocalCol_surj2039 L i z.val z.property
       exact ⟨j,Subtype.ext h⟩⟩

/-- The tag-restricted ordinary-label equivalence has inverse reading
    exactly the integer coordinate, no shared labels for distinct blocks. -/
noncomputable def qrLocalOrdE2039 (i : QRBlock k u) :
    Fin (a*L.width i-L.height i-qrMarked2039 i) ≃
      {o : qrOrdLabels2039 L // qrBlockO2039 L o = i} where
  toFun j := ⟨⟨i,j⟩,rfl⟩
  invFun o := Fin.cast (congrArg (fun j=>a*L.width j-L.height j-qrMarked2039 j) o.property) o.val.2
  left_inv j := by rfl
  right_inv := by
    rintro ⟨⟨i',j⟩,hj⟩
    change i'=i at hj
    subst i'
    rfl

#print axioms qrLocalCol_block2039
#print axioms qrLocalCol_inj2039
#print axioms qrLocalCol_surj2039
#print axioms qrLocalColE2039
#print axioms qrLocalOrdE2039
end
end RectangularH3.FAOriginalQR2039
