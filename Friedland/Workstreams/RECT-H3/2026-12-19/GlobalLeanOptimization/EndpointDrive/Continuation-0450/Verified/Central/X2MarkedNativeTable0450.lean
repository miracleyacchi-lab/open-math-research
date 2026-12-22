import X2MarkedPhysicalRecord0450
import X2PaperAmbientReceiver0225
import Mathlib.Tactic.FinCases
namespace RectangularH3.X2
open Matrix MvPolynomial LinearMap Module Submodule RectangularH3.EarlyTransport46
variable {k B Qi Ti C Qj Tj I J : Type} [Field k]
  [Fintype B] [Fintype Qi] [Fintype Ti] [Fintype C] [Fintype Qj] [Fintype Tj]
  [Fintype I] [Fintype J] [DecidableEq J]
  [DecidableEq B] [DecidableEq Qi] [DecidableEq Ti] [DecidableEq C] [DecidableEq Qj] [DecidableEq Tj]
local notation "Fi" => B⊕(Qi⊕Ti)
local notation "Fj" => C⊕(Qj⊕Tj)

omit [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq B] [DecidableEq Qi] [DecidableEq Ti] [DecidableEq C] [DecidableEq Qj] [DecidableEq Tj] in
/-- Install the already constructed physical marked short record into the
one original six-owner coefficient table, retaining the five actual planes.
No H0 re-evaluation or arbitrary substitution of local planes. -/
theorem x2_marked_native_table0450 {a b R : ℕ}
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (idx : Fin 6↪Fin a)
    (hgN : finRotate a (idx 3)=idx 4) (hgO : (G.trans (finRotate a)) (idx 3)=idx 5)
    (d r dj rj m : ℕ)
    (Ui Ug : Submodule k (Fin b→k)) (P : (Fin b→k)→ₗ[k](I→k))
    (sl : Fi→k) (sj : Fj→k) (sI sJ : k) (starJ : Tj)
    (phys : MarkedShortPhysical0450 (J:=J) d r dj rj m (balancedOwner100 a R (idx 2))
      (balancedOwner100 a R (idx 4)) Ui Ug P sl sj sI sJ starJ) :
    let M := balancedOwner100 a R
    (∀u,2≤M u+M (finRotate a u)-b) →
    (∀u,M u+M (finRotate a u)-b<b-M ((G.trans (finRotate a)) u)) →
    finrank k Ui=M (idx 1) → finrank k Ug=M (idx 3) →
    Fintype.card Fj=M (idx 0) →
    let O (u : Fin a) := x2LiteralOwnerMatrix0225 (K:=k) (m:=M) (b:=b) u
    ∃ (x : (Σ u : Fin a,Fin b×Fin (M u))→k) (GO : Submodule k (Fin b→k)),
      let Urow (u : Fin a) := ((O u).map (eval x)).mulVecLin.range
      Urow (idx 0)=phys.Jj.range ∧ Urow (idx 1)=Ui ∧ Urow (idx 2)=phys.Next ∧
      Urow (idx 3)=Ug ∧ Urow (idx 4)=phys.Out ∧ Urow (idx 5)=GO ∧
      GO⊔Ug=⊤ ∧ finrank k GO=M (idx 5) ∧ Disjoint (Ug⊓phys.Out) (Ug⊓GO) := by
  intro M hD hDout hUi hUg hj O
  let X : Fin 5→Submodule k (Fin b→k) := ![phys.Jj.range,Ui,phys.Next,Ug,phys.Out]
  have hJ : finrank k phys.Jj.range=M (idx 0) := by
    rw [LinearMap.finrank_range_of_inj phys.hJjI,Module.finrank_fintype_fun_eq_card]
    exact hj
  have hX (u : Fin 5) : finrank k (X u)=M (idx u.castSucc) := by
    fin_cases u
    · exact hJ
    · exact hUi
    · exact phys.hNextDim
    · exact hUg
    · exact phys.hOutDim
  obtain ⟨x,GO,hx,hGO,hGtop,hGdim,hDis⟩ :=
    x2_paper_ambient_receiver0225 ha (R:=R) G idx hgN.symm hgO.symm X phys.hOutUg hD hDout hX
  exact ⟨x,GO,hx 0,hx 1,hx 2,hx 3,hx 4,hGO,hGtop,hGdim,hDis⟩
#print axioms x2_marked_native_table0450
end RectangularH3.X2
