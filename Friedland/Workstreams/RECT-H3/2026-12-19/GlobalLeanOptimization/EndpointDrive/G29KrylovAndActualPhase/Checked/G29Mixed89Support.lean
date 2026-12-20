import G29Mixed89SupportReceipt0
import G29Mixed89SupportReceipt1
import G29Mixed89SupportReceipt2
import G29Mixed89SupportReceipt3
import G29Mixed89SupportReceipt4
import G29Mixed89SupportReceipt5
import G29Mixed89SupportReceipt6
import G29Mixed89SupportReceipt7

namespace RectangularH3.External.G29.Mixed89
open RectangularH3.Packet RectangularH3.SparsePeeling Matrix
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 7000000

theorem check_all_indices (i : Fin 1387) : checkIndex i=true := by
  have hi := i.isLt
  by_cases h0 : i.val<174
  · let j : Fin 174 := ⟨i.val-0,by omega⟩
    have he : (⟨0+j.val,by have := j.isLt; omega⟩ : Fin 1387)=i := by
      apply Fin.ext
      change 0+(i.val-0)=i.val
      omega
    exact he ▸ receipt0 j
  by_cases h1 : i.val<348
  · let j : Fin 174 := ⟨i.val-174,by omega⟩
    have he : (⟨174+j.val,by have := j.isLt; omega⟩ : Fin 1387)=i := by
      apply Fin.ext
      change 174+(i.val-174)=i.val
      omega
    exact he ▸ receipt1 j
  by_cases h2 : i.val<522
  · let j : Fin 174 := ⟨i.val-348,by omega⟩
    have he : (⟨348+j.val,by have := j.isLt; omega⟩ : Fin 1387)=i := by
      apply Fin.ext
      change 348+(i.val-348)=i.val
      omega
    exact he ▸ receipt2 j
  by_cases h3 : i.val<696
  · let j : Fin 174 := ⟨i.val-522,by omega⟩
    have he : (⟨522+j.val,by have := j.isLt; omega⟩ : Fin 1387)=i := by
      apply Fin.ext
      change 522+(i.val-522)=i.val
      omega
    exact he ▸ receipt3 j
  by_cases h4 : i.val<870
  · let j : Fin 174 := ⟨i.val-696,by omega⟩
    have he : (⟨696+j.val,by have := j.isLt; omega⟩ : Fin 1387)=i := by
      apply Fin.ext
      change 696+(i.val-696)=i.val
      omega
    exact he ▸ receipt4 j
  by_cases h5 : i.val<1044
  · let j : Fin 174 := ⟨i.val-870,by omega⟩
    have he : (⟨870+j.val,by have := j.isLt; omega⟩ : Fin 1387)=i := by
      apply Fin.ext
      change 870+(i.val-870)=i.val
      omega
    exact he ▸ receipt5 j
  by_cases h6 : i.val<1218
  · let j : Fin 174 := ⟨i.val-1044,by omega⟩
    have he : (⟨1044+j.val,by have := j.isLt; omega⟩ : Fin 1387)=i := by
      apply Fin.ext
      change 1044+(i.val-1044)=i.val
      omega
    exact he ▸ receipt6 j
  let j : Fin 169 := ⟨i.val-1218,by omega⟩
  have he : (⟨1218+j.val,by have := j.isLt; omega⟩ : Fin 1387)=i := by
    apply Fin.ext
    change 1218+(i.val-1218)=i.val
    omega
  exact he ▸ receipt7 j

theorem checkIndex_read (i : Fin 1387) :
    i∈orderedSupport i ∧ ∀ j∈orderedSupport i, permitted rowFirst i j := by
  have h := check_all_indices i
  rw [checkIndex,Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1, ?_⟩
  intro j hj
  have hh := List.all_eq_true.mp h.2 j hj
  unfold edgeAllowed Edge.check at hh
  unfold permitted
  by_cases he : i=j
  · subst j
    simp
  · rw [if_neg he] at hh
    by_cases hlt : i<j
    · rw [if_pos hlt] at hh
      exact ⟨fun _ => by simpa using hh,fun hz => (lt_asymm hlt hz).elim⟩
    · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (fun h => he h.symm)
      rw [if_neg hlt,if_pos hgt] at hh
      exact ⟨fun hz => (hlt hz).elim,fun _ => hh⟩

def ordered89 : Matrix (Fin 1387) (Fin 1387) ℂ :=
  (projected89.submatrix colOrder rowOrder).transpose

theorem ordered89_read (i j : Fin 1387) :
    ordered89 i j = if j∈orderedSupport i then 1 else 0 := by
  change projected89 (colOrder j) (rowOrder i) = _
  simp only [projected89_read,orderedSupport_exact]

theorem projected89_surjective : Function.Surjective projected89.mulVec := by
  have h := (RectangularH3.SparsePeeling.bijective ordered89 rowFirst
    (fun i j hn => by
      rw [ordered89_read] at hn
      apply (checkIndex_read i).2 j
      by_contra hm
      simp [hm] at hn)
    (fun i => by rw [ordered89_read,if_pos (checkIndex_read i).1]; exact one_ne_zero)).2
  have hu := Matrix.mulVec_surjective_iff_isUnit.mp h
  have ht : Function.Surjective (projected89.submatrix colOrder rowOrder).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr (by simpa [ordered89] using hu)
  have ht' := RectangularH3.Packet.surj_mulVec_submatrix_equiv _ colOrder.symm rowOrder.symm ht
  simpa [Matrix.submatrix_submatrix] using ht'

#print axioms check_all_indices
#print axioms projected89_surjective
end
end RectangularH3.External.G29.Mixed89
