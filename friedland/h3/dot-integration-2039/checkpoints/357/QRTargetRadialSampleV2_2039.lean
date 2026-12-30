import QRGroupedTargetSampleV4_2039

/- Full actual radial rank in each original B block, independent of
   local correction rank. The witness is a coordinate pure product
   chosen for each actual ordinary label, avoiding ALL fixed marks.
   Later common double-supported evaluation combines these samples with
   all true physical ambient slices. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
noncomputable section
variable {K A B:Type*} [Field K]
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {q s:ℕ}

theorem qrTargetRadialSample2039 (fixed:Fin s↪A×B)
    (ordinary:Fin q↪{d:A×B // d∉Set.range fixed}):
    ∃ u:qrTargetVars2039 q A B→K,
      Function.Surjective ((qrTargetRadialPoly2039 fixed).map (eval u)).mulVec := by
  classical
  let cell:Fin q⊕Fin s→A×B:=Sum.elim (fun i=>(ordinary i).val) fixed
  have inj:Function.Injective cell:=by
    intro i j h
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (ordinary.injective (Subtype.ext h))
    · exact False.elim ((ordinary i).property ⟨j,h.symm⟩)
    · exact False.elim ((ordinary j).property ⟨i,h⟩)
    · exact congrArg Sum.inr (fixed.injective h)
  let u:qrTargetVars2039 q A B→K:=Sum.elim
    (fun p=>if p.2=(ordinary p.1).val.1 then 1 else 0)
    (fun p=>if p.2=(ordinary p.1).val.2 then 1 else 0)
  have eq (i:Fin q⊕Fin s) (d:A×B):
      eval u (qrTargetRadialPoly2039 fixed i d)=if d=cell i then 1 else 0:=by
    rcases i with i|i
    · simp only [qrTargetRadialPoly2039,map_mul,eval_X,u,Sum.elim_inl,Sum.elim_inr,cell]
      by_cases h1:d.1=(ordinary i).val.1 <;> by_cases h2:d.2=(ordinary i).val.2 <;>
        simp [h1,h2,Prod.ext_iff]
    · by_cases h:d=fixed i <;> simp [qrTargetRadialPoly2039,cell,h]
  refine ⟨u,qrOntoOfUnitColumns2039 _ cell ?_⟩
  intro i j
  change eval u (qrTargetRadialPoly2039 fixed j (cell i))=_
  rw [eq]
  by_cases h:i=j
  · subst i;simp
  · have ne:cell i≠cell j:=fun e=>h (inj e)
    simp [ne,Ne.symm h]

#print axioms qrTargetRadialSample2039
end
end RectangularH3.FBOriginalV24
