import Drop713
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 68000

def staircase877 (w t:ℕ) := ∑ j∈Finset.range t,(w-j)

theorem drop877 {V:Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {k w:ℕ} (C:Fin (k+1)→Submodule ℂ V)
    (dim:∀i,finrank ℂ (C i)+w=finrank ℂ V)
    (cost:∀(S:Finset (Fin (k+1))) i,i∉S →
      finrank ℂ ((⨅t∈S,C t)⊔C i : Submodule ℂ V)+min w S.card≤finrank ℂ V)
    (dead:∀x:V,(∀i,x∈C i)→x=0) :
    finrank ℂ V≤staircase877 w (k+1) := by
  classical
  let I (s:Finset (Fin (k+1))) : Submodule ℂ V:=⨅t∈s,C t
  have step (s:Finset (Fin (k+1))):
      finrank ℂ V≤finrank ℂ (I s)+staircase877 w s.card:=by
    induction s using Finset.induction_on with
    | empty =>
      have h:I ∅=⊤:=by ext x;simp only [I,Submodule.mem_iInf];simp
      rw [h];simp [staircase877]
    | @insert i s h ih =>
      have t:=Submodule.finrank_sup_add_finrank_inf_eq (I s) (C i)
      have changeI:I (insert i s)=I s⊓C i:=by
        ext x
        simp only [I,Submodule.mem_inf,Submodule.mem_iInf,Finset.mem_insert]
        constructor
        · exact fun hx=>⟨fun z hz=>hx z (.inr hz),hx i (.inl rfl)⟩
        rintro ⟨hx,hi⟩ z (rfl|hz)
        · exact hi
        exact hx z hz
      have d:=dim i
      have bill:=cost s i h
      change finrank ℂ (I s⊔C i : Submodule ℂ V)+min w s.card≤finrank ℂ V at bill
      rw [changeI,Finset.card_insert_of_notMem h]
      unfold staircase877 at ih ⊢
      rw [Finset.sum_range_succ]
      omega
  have last:I Finset.univ=⊥:=by
    apply eq_bot_iff.mpr
    intro v hv
    apply dead
    exact fun i=>(Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hv i) (Finset.mem_univ _)
  have endpt:=step Finset.univ
  rwa [last,finrank_bot,zero_add,Finset.card_univ,Fintype.card_fin] at endpt
#print axioms drop877
end
end RectangularH3.PaperPencil
