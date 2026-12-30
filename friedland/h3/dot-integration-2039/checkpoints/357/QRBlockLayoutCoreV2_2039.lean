import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic

/- Literal V24 Q block layout, no rank assertion. One actual marked
   product per first k block, no marked product in other blocks.
   Ordinary and unmarked-coordinate labels are genuine dependent sums. -/
namespace RectangularH3.FAOriginalQR2039
open scoped BigOperators
noncomputable section

abbrev QRBlock (k u : ℕ) := Fin k ⊕ Fin u

def qrMarked2039 {k u : ℕ} : QRBlock k u → ℕ
  | .inl _ => 1
  | .inr _ => 0

structure QRLayout2039 (a b r k u : ℕ) where
  width : QRBlock k u → ℕ
  height : QRBlock k u → ℕ
  width_pos : ∀ i, 0 < width i
  fit : ∀ i, height i + qrMarked2039 i ≤ a * width i
  hwidth : ∑ i, width i = b
  hheight : ∑ i, height i = a*b-r
  hB : ∑ i, (width i - qrMarked2039 i) = b-k
  hO : ∑ i, (a*width i-height i-qrMarked2039 i) = r-k
  ka : k ≤ a
  kb : k ≤ b
  kr : k ≤ r

variable {a b r k u : ℕ} (L : QRLayout2039 a b r k u)

abbrev qrBLabels2039 := Σ i : QRBlock k u, Fin (L.width i - qrMarked2039 i)
abbrev qrOrdLabels2039 := Σ i : QRBlock k u, Fin (a*L.width i-L.height i-qrMarked2039 i)

/-- Finiteness and cardinalities are literal actual coordinate counts,
    with the single fixed marked coordinate excluded, never an extra
    freely independent ordinary label. -/
theorem qrBLabels_card2039 : Fintype.card (qrBLabels2039 L) = b-k := by
  simpa [qrBLabels2039, Fintype.card_sigma] using L.hB

theorem qrOrdLabels_card2039 : Fintype.card (qrOrdLabels2039 L) = r-k := by
  simpa [qrOrdLabels2039, Fintype.card_sigma] using L.hO

noncomputable def qrBFreeE2039 : Fin (b-k) ≃ qrBLabels2039 L :=
  Fintype.equivOfCardEq (by simp [qrBLabels_card2039])

noncomputable def qrAxisAE2039 : Fin k ⊕ Fin (a-k) ≃ Fin a :=
  Fintype.equivOfCardEq (by simp; omega)

noncomputable def qrAxisBE2039 : Fin k ⊕ Fin (b-k) ≃ Fin b :=
  Fintype.equivOfCardEq (by simp; omega)

noncomputable def qrTagE2039 : Fin k ⊕ qrOrdLabels2039 L ≃ Fin r :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin, qrOrdLabels_card2039, Fintype.card_fin]; omega)

/-- Actual block of a B coordinate: use the actual marked row/column
    split equivalence; each marked B label is in its own first block. -/
def qrBlockB2039 (j : Fin b) : QRBlock k u :=
  match (qrAxisBE2039 L).symm j with
  | .inl i => .inl i
  | .inr v => (qrBFreeE2039 L v).1

def qrBlockO2039 (o : qrOrdLabels2039 L) : QRBlock k u := o.1

def qrBlockR2039 (j : Fin r) : QRBlock k u :=
  match (qrTagE2039 L).symm j with
  | .inl i => .inl i
  | .inr o => o.1

theorem qrBlockB_mark2039 (i : Fin k) :
    qrBlockB2039 L (qrAxisBE2039 L (.inl i)) = .inl i := by
  simp [qrBlockB2039]

theorem qrBlockB_free2039 (v : Fin (b-k)) :
    qrBlockB2039 L (qrAxisBE2039 L (.inr v)) = (qrBFreeE2039 L v).1 := by
  simp [qrBlockB2039]

theorem qrBlockR_mark2039 (i : Fin k) :
    qrBlockR2039 L (qrTagE2039 L (.inl i)) = .inl i := by
  simp [qrBlockR2039]

theorem qrBlockR_ord2039 (o : qrOrdLabels2039 L) :
    qrBlockR2039 L (qrTagE2039 L (.inr o)) = qrBlockO2039 L o := by
  simp [qrBlockR2039, qrBlockO2039]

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
      ⟨.inr h, ⟨j.val, by simpa [qrMarked2039] using j.isLt⟩⟩))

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
  apply (qrAxisBE2039 L).injective at h
  rcases i with i|i
  · by_cases hx:x.val=0 <;> by_cases hy:y.val=0
    · exact Fin.ext (hx.trans hy.symm)
    · simp [qrLocalCol2039,hx,hy] at h
    · simp [qrLocalCol2039,hx,hy] at h
    · have he:((qrBFreeE2039 L).symm
          ⟨Sum.inl i,⟨x.val-1,by have ht:=x.isLt; simp [qrMarked2039]; omega⟩⟩)=
        ((qrBFreeE2039 L).symm
          ⟨Sum.inl i,⟨y.val-1,by have ht:=y.isLt; simp [qrMarked2039]; omega⟩⟩):=by
        simpa [qrLocalCol2039,hx,hy] using h
      have v:=congrArg (fun z:qrBLabels2039 L=>z.2.val) ((qrBFreeE2039 L).symm.injective he)
      apply Fin.ext
      omega
  · have he:((qrBFreeE2039 L).symm
        ⟨Sum.inr i,⟨x.val,by simpa [qrMarked2039] using x.isLt⟩⟩)=
      ((qrBFreeE2039 L).symm
        ⟨Sum.inr i,⟨y.val,by simpa [qrMarked2039] using y.isLt⟩⟩):=by
      simpa [qrLocalCol2039] using h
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
      rw [←hv]
      congr 2
      apply Fin.ext
      simp [j]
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
  invFun o := Fin.cast (by rw [←o.property]; rfl) o.val.2
  left_inv j := by rfl
  right_inv := by
    rintro ⟨⟨i',j⟩,hj⟩
    change i'=i at hj
    subst i'
    rfl

end
end RectangularH3.FAOriginalQR2039
