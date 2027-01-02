import U2Velocity82
import U2Kernels82
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
open RectangularH3.DuetU2 Global78 Assembly Glue78 Glue78.Relax
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3000000
namespace Tangent82
variable {a b c t n z : ℕ} {T : Table} {i : Fin a}

variable {U:Fin a → Submodule ℂ (C b)} (D:Assembly T a b z U)
    (u:Idx T a ↪ Fin n) (V:Data n b c ℂ) (x:Coord → ℂ) (Z:Matrix (Fin n) (Fin c) ℂ)
    (E:Nets T a b c n z) (W:D.Bases) (v:Fin n → ℂ)

theorem incl_top {J A B:Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (f:A →ₗ[ℂ] B) (onto:Function.Surjective f) (X:J → A) (h:span ℂ (Set.range X)=⊤)
    (S:Submodule ℂ B) (p:∀ j,f (X j)∈S) : S=⊤ := by
  have l:span ℂ (Set.range X) ≤ S.comap f := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact p j
  rw [h] at l
  apply eq_top_iff.mpr
  intro w _
  obtain ⟨t,rfl⟩:=onto w
  exact l (mem_top (R:=ℂ) (x:=t))

def weight (k:Change T a) : Idx T a → Idx T a → ℂ := coeff k.1 k.2.1 (W k.1 k.2.2).val

theorem actual_grid (ha:3≤a) (test:ChecksRep T a z) (reg:Regular V.A)
    (slots:SlotsOf T a n u) (rz:Regular Z)
    (eq:blocks u (D.rebase u V.A)=blocks u V.A)
    (mem:∀ i w,w∈(D.f i).W ↔ weighted u (D.rebase u V.A) i w∈blocks u (D.rebase u V.A) (next59 i))
    (cs:Charts78 u V x (D.rebase u V.A) E)
    (top:Global78.Full D u (D.rebase u V.A) Z E W v) :
    GridSpan a b c n := by
  classical
  let Y:=D.rebase u V.A
  have nonempty : Nonempty (Fin a) := ⟨⟨0,by omega⟩⟩
  obtain ⟨fit,_,_,_⟩:=(cs (Classical.choice nonempty)).2.1.1
  have card:=card_idx (by omega:0<a) fit.mass
  have sur:Function.Surjective u := ((Fintype.bijective_iff_injective_and_card u).mpr
    ⟨u.injective,by rw [card,Fintype.card_fin]⟩).surjective
  choose inv hi using sur
  obtain ⟨τ,η,sep,_,full⟩:=top
  have rel (k:Change T a) : ∃ γ:Idx T a → C c,
      RelOK group next59 (atIdx u Y) (atIdx u Z) 0 γ 0 (weight D W k) :=
    relation u Y Z ha k.1 k.2.1 (W k.1 k.2.2).val ((mem _ _).mp (W k.1 k.2.2).property)
  choose γ hγ using rel
  let ord : Ordinary T a z → Idx T a := fun k=>inv ((E k.1).pair.right.keep k.2)
  have result:ComplexSpanD a b c (Fintype.card (Idx T a)) := by
    refine lemma733_quot (N:=2) (K:=fun i:Fin a=>(site T z i.val).K)
      (ℓ:=fun i:Fin a=>(site T z i.val).l) (by decide)
      group next59 (stamps D τ) (vel D u v η) (atIdx u Y) (atIdx u Z)
      (projY Y E) (projZ Z E)
      (ontoZ Z E rz) (inY u Y E V x ha cs eq) (inZ u Y Z E V x ha slots cs rz)
      (covers u Y E V x ha test cs eq reg _ sep)
      ord (fun k=>ev k.1) (weight D W)
      (fun k=>coeff_ok k.1 k.2.1 _ _ (sep k.1))
      (fun _=>0) γ (fun _=>0) hγ ?_
    apply incl_top (pack T a z) pack_onto (fun k=>(rows D u Y Z E W v k).actual τ η) full
    rintro (⟨i,p⟩|⟨i,q,l⟩)
    · simp only [rows,Sum.elim_inl,fixed_actual,ordinary,pack_tensor]
      apply subset_span
      refine ⟨_,Or.inl ⟨⟨i,p⟩,rfl⟩,?_⟩
      simp only [ord,atIdx,hi]
      rfl
    · rw [show rows D u Y Z E W v (.inr ⟨i,q,l⟩)=changeRow D u Y Z E W v i q l from rfl]
      rw [show Y=D.rebase u V.A from rfl,project_change]
      apply (Submodule.neg_mem_iff _).mp
      rw [←map_neg]
      apply subset_span
      exact ⟨_,Or.inr ⟨⟨i,q,l⟩,rfl⟩,rfl⟩
  change ComplexSpan a b c (Fintype.card (Idx T a)) at result
  rw [card] at result
  exact grid_of_complex result

#print axioms actual_grid

end Tangent82
end
end RectangularH3.U2Jan.High77

