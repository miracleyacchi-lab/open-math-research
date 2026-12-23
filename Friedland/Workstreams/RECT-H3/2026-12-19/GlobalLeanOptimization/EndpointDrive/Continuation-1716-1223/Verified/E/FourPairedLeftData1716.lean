import FourPairedSideData1716
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Classical
noncomputable section

/-- q≥2: prescribe δ actual stationary L rows. Both diagonal factors,
the central root set and the paired labels belong to the same finite
root roster. The last-δ covector restriction is exactly identity. -/
theorem paired_left_data1716 {l q v δ:ℕ}
    (hl:2≤l) (hq:2≤q) (hv:v≤l) (hδ:δ≤l)
    (hCap:δ≤(l/2)*(q-1)) (B:Matrix (Fin l) (Fin l) ℂ[X]) (tB:Fin l→ℂ):
    Nonempty (PairedSideData1716 (q:=q) hv hδ B tB) := by
  classical
  obtain ⟨J0,K0,hJ,hSame,hDis⟩:=paired_left_slots1550 hl hq hδ hCap
  let J:Fin δ↪PairedSideSlot1716 l q v:=J0.trans Function.Embedding.inl
  let K:Fin δ↪PairedSideSlot1716 l q v:=K0.trans Function.Embedding.inl
  have hJK:∀s t,J s≠K t:=fun s t h=>hDis s t (Sum.inl.inj h)
  obtain ⟨u,hU,hEq,hOnly⟩:=paired_side_values1716 J K hJK (insert 0 (Finset.univ.image tB))
  have hU0:∀a,u a≠0:=by
    intro a h
    exact hU a (by simp [h])
  have hSep:∀a j,u a≠tB j:=by
    intro a j h
    exact hU a (by rw [h]; simp)
  have hCoord(s:Fin δ):(J0 s).1≠(K0 s).1:=fun h=>hDis s s (Prod.ext h (hSame s))
  refine ⟨⟨J,K,u,hJK,hU0,hEq,hOnly,hSep,?_,?_,?_,?_⟩⟩
  · intro j i k he
    rcases hOnly (Sum.inl (j,i)) (Sum.inl (j,k)) he with h|h|h
    · exact congrArg Prod.snd (Sum.inl.inj h)
    · obtain ⟨s,ha,hb⟩:=h
      have hj:j=(J0 s).1:=congrArg Prod.fst (Sum.inl.inj ha)
      have hk:j=(K0 s).1:=congrArg Prod.fst (Sum.inl.inj hb)
      exact (hCoord s (hj.symm.trans hk)).elim
    · obtain ⟨s,ha,hb⟩:=h
      have hj:j=(J0 s).1:=congrArg Prod.fst (Sum.inl.inj hb)
      have hk:j=(K0 s).1:=congrArg Prod.fst (Sum.inl.inj ha)
      exact (hCoord s (hj.symm.trans hk)).elim
  · intro j i k _
    have hi:=i.isLt
    have hk:=k.isLt
    exact Fin.ext (by split_ifs at hi hk <;> omega)
  · intro a b he
    rcases hOnly (Sum.inl a) (Sum.inr b) he with h|h|h
    · cases h
    · obtain ⟨s,_,hb⟩:=h
      change Sum.inr b=Sum.inl (K0 s) at hb
      cases hb
    · obtain ⟨s,_,hb⟩:=h
      change Sum.inr b=Sum.inl (J0 s) at hb
      cases hb
  · let j:Fin δ↪Fin l:=⟨fun s=>(J0 s).1,fun s t he=>Fin.ext (by
        have ha:=congrArg Fin.val he
        rw [hJ,hJ] at ha
        omega)⟩
    exact paired_left_tail_covectors1630 hδ j hJ

#print axioms paired_left_data1716
end
end RectangularH3.Four.V24
