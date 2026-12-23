import FourPairedOwnSupport1520
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- Original last δ coordinates of the final (k-1)th ℓ-vector. -/
def pairedTailIndex1550 {l δ:ℕ} (hδ:δ≤l):Fin δ↪Fin l :=
  ⟨fun s=>⟨l-δ+s.val,by have:=s.isLt;omega⟩,by
    intro i j he
    have hh:=congrArg Fin.val he
    change l-δ+i.val=l-δ+j.val at hh
    exact Fin.ext (by omega)⟩

/-- The extra donor covectors supplied by the actual repeated-root
construction must have independent restrictions on precisely the last
δ coordinates. With the forward carry support, these exact tests kill
the original shared last column. -/
theorem paired_tail_detect1550 {l δ:ℕ} (hδ:δ≤l)
    (ζ:Fin δ→Fin l→ℂ)
    (hI:Function.Injective (Matrix.of (fun i j=>ζ i (pairedTailIndex1550 hδ j))).mulVec)
    (X:Fin l→ℂ) (hSupp:∀i,i.val<l-δ→X i=0)
    (hTest:∀i,dotProduct (ζ i) X=0) : X=0 := by
  classical
  let J:=pairedTailIndex1550 hδ
  let W:=Matrix.of (fun i j=>ζ i (J j))
  have hK:W.mulVec (X∘J)=0 := by
    funext i
    change (∑ j:Fin δ,ζ i (J j)*X (J j))=0
    have h:=hTest i
    unfold dotProduct at h
    have hh:(∑ j:Fin δ,ζ i (J j)*X (J j))=(∑ j:Fin l,ζ i j*X j) := by
      calc
        _ = ∑ j ∈ (Finset.univ : Finset (Fin δ)).image J, ζ i j * X j := by rw [Finset.sum_image J.injective.injOn]
        _ = _ := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hnot
          have hj:j.val<l-δ := by
            by_contra! hn
            let a:Fin δ:=⟨j.val-(l-δ),by have:=j.isLt;omega⟩
            apply hnot
            exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,Fin.ext (by
              change l-δ+a.val=j.val
              dsimp[a];omega)⟩
          rw [hSupp j hj,mul_zero]
    exact hh.trans h
  have hX:X∘J=0 := hI (by rw [Matrix.mulVec_zero];exact hK)
  funext j
  by_cases hj:j.val<l-δ
  · exact hSupp j hj
  · let a:Fin δ:=⟨j.val-(l-δ),by have:=j.isLt;omega⟩
    have he:J a=j := Fin.ext (by
      change l-δ+a.val=j.val
      dsimp[a];omega)
    rw [←he]
    exact congrFun hX a

#print axioms paired_tail_detect1550
end
end RectangularH3.Four.V24
