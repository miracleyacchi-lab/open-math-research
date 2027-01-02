import U2SameChart78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2800000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open Compact (B)
open Assembly
variable (u:Idx (instanceTable a b t) a ↪ Fin n) (V:Data n b c ℂ) (x:Coord → ℂ)
   (D:Assembly (instanceTable a b t) a b z (blocks u V.A))
   (Y:Matrix (Fin n) (Fin b) ℂ) (E:Nets (instanceTable a b t) a b c n z)
   (g:∀ i:Fin a,C (((instanceTable a b t)).K i.val) ≃ₗ[ℂ] C (((instanceTable a b t)).K i.val))

def Permitted :=
  ∀ g:∀ i:Fin a,C (((instanceTable a b t)).K i.val) ≃ₗ[ℂ] C (((instanceTable a b t)).K i.val),
    Stable (T:=(instanceTable a b t)) (U:=blocks u V.A) (Pic E Y) g →
    ∃ (D':Assembly (instanceTable a b t) a b z (blocks u V.A)) (Y':Matrix (Fin n) (Fin b) ℂ) (W':D'.Bases),
    D'.Large ∧ D'.Restore ∧ D'.S=D.S ∧
    (∀ j,(D'.f j).W=(D.f j).W ∧ (D'.f j).E=(D.f j).E) ∧
    Y'=D'.rebase u V.A ∧ blocks u Y'=blocks u V.A ∧
    (∀ i w, weighted u Y' i w=(D'.f i).φ w) ∧
    (∀ i w, w∈(D'.f i).W ↔ weighted u Y' i w∈blocks u Y' (next59 i)) ∧
    Transfer u D' V Y' x ∧ Charts78 u V x Y' E ∧ D'.Routed u Y' E W' ∧
    (∀ i,At78 u V D' Y' E W' i) ∧ (∀ i,FreeIncoming u V D' Y' E i) ∧
    Rescaled Y Y' E ∧
    ∀ j:Fin a,∀ w,pivot78 E Y (next59 j) • Pic E Y' (next59 j) (weighted u Y' j w)=
      pivot78 E Y' (next59 j) • g (next59 j) (Pic E Y (next59 j) (weighted u Y j w))

theorem permitted (lo:5≤a) (hi:a≤8) (test:ChecksRep (instanceTable a b t) a z) (reg:Regular V.A)
    (slots:SlotsOf (instanceTable a b t) a n u) (ss:∀ i,(D.S i).s=readGroup u V.s i) (lg:D.Large)
    (ap:Applied a z (instanceTable a b t) V x) (eq:Y=D.rebase u V.A)
    (cs:Charts78 u V x Y E) : Permitted u V x D Y E := by
  intro g st
  have ha:3≤a:=by omega
  obtain ⟨D',lg',re,s,h⟩:=joint_ready u V x D Y E g lo hi test reg lg cs st
  let Y':=D'.rebase u V.A
  have tr:=transfer slots V reg D' (by rw [s];exact ss) x ap
  obtain ⟨cs',fac⟩:=same_chart u V x Y Y' E reg slots (by rw [eq,D.blocks_eq]) (D'.blocks_eq _ _) cs
  have ker (i:Fin a): LinearMap.ker (Pic E Y' i)=blocks u V.A (killedGroup i) := by
    obtain ⟨_,_,_,_,k⟩:=cs' i
    exact k
  obtain ⟨W',run⟩:=D'.arrange u V.A E ha test ker
  refine ⟨D',Y',W',lg',re,s,fun j=>⟨(h j).1,(h j).2.1⟩,rfl,D'.blocks_eq _ _,
    D'.weighted_eq _ _,D'.exact_intersection _ _,tr,cs',run,
    all_at u V x D' Y' E W' ha slots lg' cs' run,free_incoming u V x D' Y' E W' ha reg lg' cs' run,fac,?_⟩
  have we (j:Fin a) (w:C (((instanceTable a b t)).M j.val)) : weighted u Y j w=(D.f j).φ w:= by
    rw [eq,D.weighted_eq]
  intro j w
  rw [we,D'.weighted_eq]
  exact rescaled_act u V D D' Y Y' E g fac j (h j).2.2 w

#print axioms permitted
end
end RectangularH3.U2Jan.High77
