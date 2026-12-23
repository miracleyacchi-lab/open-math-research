import FourPairedBase1520
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- The only remaining own-slice coordinates in the actual paired
configuration are exactly δ scalars α_s, on original donor labels and
the partner's B coordinate. This is the precise additional conormal
used by the reverse-side rank in §6.23–24. -/
theorem paired_exception_formula1550 {B M δ l:ℕ}
    (Y:Matrix (Fin B) (Fin M) ℂ) (sel:Fin δ↪Fin M)
    (t:Fin M→ℂ) (ht:Function.Injective t)
    (hY:Function.Surjective Y.mulVec) (w:Fin M→ℂ)
    (hw:Y.mulVec w=0) (hn:∀i,w i≠0)
    (F:Matrix (Fin ((M+δ)+l)) (Fin 2×Fin (B+δ)) ℂ)
    (hAnn:∀ a:ArmIndex 2 (B+δ) ((M+δ)+l) (M+δ),
      (∑ p:Fin ((M+δ)+l)×(Fin 2×Fin (B+δ)),
        tangentMatrix (fun j h=>if h=0 then 1 else t (pairedIndex1520 sel j))
        (fun j v=>pairedY1520 (δ:=δ) Y v j)
        (fun j=>Pi.single (Fin.castAdd l j) 1) (p.2.1,p.2.2,p.1) a * F p.1 p.2)=0) :
    ∃α:Fin δ→ℂ, ∀ i:Fin (M+δ),∀h:Fin 2,∀v:Fin (B+δ),
      F (Fin.castAdd l i) (h,v)=
        ∑s:Fin δ, if i=Fin.castAdd δ (sel s) ∧ v=Fin.natAdd B s then
          α s*(if h=0 then -t (sel s) else 1) else 0 := by
  classical
  obtain ⟨_,hRow,hSupp⟩:=paired_base_conormal1520 Y sel t ht hY w hw hn F hAnn
  let α(s:Fin δ):ℂ:=F (Fin.castAdd l (Fin.castAdd δ (sel s))) (1,Fin.natAdd B s)
  refine ⟨α,?_⟩
  intro i h v
  by_cases he:∃s:Fin δ,i=Fin.castAdd δ (sel s)∧v=Fin.natAdd B s
  · obtain ⟨s,hi,hv⟩:=he
    rw [Finset.sum_eq_single s]
    · rw [if_pos ⟨hi,hv⟩,hi,hv]
      by_cases h0 : h=0
      · rw [h0,if_pos rfl]
        have h:=hRow (Fin.castAdd δ (sel s)) (Fin.natAdd B s)
        simp only [pairedIndex1520,Fin.addCases_left,id_eq] at h
        change _+t (sel s)*α s=0 at h
        linear_combination h
      · have h1:h=1:=Fin.ext (by
          have hh:=h.isLt
          have hz:h.val≠0:=fun he=>h0 (Fin.ext he)
          omega)
        rw [h1,if_neg (by decide : (1:Fin 2)≠0),mul_one]
    · intro j _ hj
      apply if_neg
      rintro ⟨_,hv'⟩
      apply hj
      apply Fin.ext
      have he:=congrArg Fin.val (hv'.symm.trans hv)
      change B+j.val=B+s.val at he
      omega
    · simp
  · have hZ:=hSupp i v (fun j hj hv=>he ⟨j,hj,hv⟩) h
    rw [hZ]
    symm
    apply Finset.sum_eq_zero
    intro s _
    exact if_neg (fun h=>he ⟨s,h⟩)

#print axioms paired_exception_formula1550
end
end RectangularH3.Four.V24
