import U2Splice79
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3600000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly

theorem axes_rank (I:Finset (Fin m)) : finrank ℂ ↥(baseCols I)=I.card := by
  have li:LinearIndependent ℂ (fun i:↥I=>(Pi.single i.val (1:ℂ):C m)):=by
    simpa only [Function.comp_def,Pi.basisFun_apply] using
      (Pi.basisFun ℂ (Fin m)).linearIndependent.comp (fun i:↥I=>i.val) Subtype.val_injective
  rw [baseCols,finrank_span_eq_card li,Fintype.card_coe]

theorem axes_free (X:Submodule ℂ (C m)) (J:Finset (Fin m)) (v:ℕ)
    (room:v+finrank ℂ ↥X≤J.card) :
    ∃ I:Finset (Fin m), I ⊆ J ∧ I.card=v ∧ Disjoint (baseCols I) X := by
  induction v with
  | zero =>
    refine ⟨∅,Finset.empty_subset _,rfl,?_⟩
    have e:baseCols (∅:Finset (Fin m)) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,_⟩
      exact (Finset.notMem_empty _ i.2).elim
    exact disjoint_bot_left.mono_left e
  | succ v ih =>
    obtain ⟨I,sub,ct,ok⟩:=ih (by omega)
    have want:∃i∈J,Pi.single i (1:ℂ)∉baseCols I ⊔ X := by
      by_contra! no
      have le:baseCols J≤baseCols I ⊔ X:=by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact no _ i.property
      have bd:=Submodule.finrank_mono le
      have eq:=Submodule.finrank_sup_add_finrank_inf_eq (baseCols I) X
      rw [axes_rank] at bd eq
      omega
    obtain ⟨j,hj,ne⟩:=want
    have out:j∉I:=fun h=>ne (Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j,h⟩,rfl⟩))
    refine ⟨insert j I,Finset.insert_subset hj sub,by rw [Finset.card_insert_of_notMem out,ct],?_⟩
    let Y:=span ℂ ({Pi.single j (1:ℂ)}:Set (C m))
    have add:baseCols (insert j I)≤baseCols I ⊔ Y:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨r,hr⟩,rfl⟩
      rcases Finset.mem_insert.mp hr with rfl|hr
      · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨_,hr⟩,rfl⟩)
    have dj:Disjoint (baseCols I ⊔ X) Y:=Submodule.disjoint_span_singleton.mpr (fun e=>(ne e).elim)
    apply Submodule.disjoint_def.mpr
    intro w hw hx
    obtain ⟨u,hu,y,hy,ey⟩:=Submodule.mem_sup.mp (add hw)
    have h:y∈baseCols I ⊔ X:=by
      rw [show y=w-u by rw [←ey];abel]
      exact (baseCols I ⊔ X).sub_mem (Submodule.mem_sup_right hx) (Submodule.mem_sup_left hu)
    rw [Submodule.disjoint_def.mp dj y h hy,add_zero] at ey
    exact Submodule.disjoint_def.mp ok w (ey ▸ hu) hx

#print axioms axes_rank
#print axioms axes_free
end Receiver79
end
end RectangularH3.U2Jan.High77
