import MatchingReceiverExterior
import MatchingSliceLayout
import MatchingCoupledRows

namespace RectangularH3.Boundary.Matching
open RectangularH3.Packet
noncomputable section

variable {c r t q : ℕ}

/-- Neighbor permutations indexed by offsets; each donor has distinct
receivers none of which is the donor. -/
structure CoupledLayout (c q : ℕ) where
  edge : Fin q → Fin c ≃ Fin c
  unique : ∀ g, Function.Injective (fun i => edge i g)
  ne_self : ∀ i g, edge i g ≠ g

def multiBlock (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (g : Fin c) : Fin t ⊕ Fin (q*t) ↪ Fin r :=
  let f : Fin t ⊕ Fin (q*t) → Fin c × Fin t :=
    Sum.elim (fun k => (g,k))
      (fun d => ((E.edge (finProdFinEquiv.symm d).1).symm g,(finProdFinEquiv.symm d).2))
  ⟨fun p => Q (f p),by
      intro x y h
      have hxy := Q.injective h
      cases x with
      | inl u =>
        cases y with
        | inl v => exact congrArg Sum.inl (Prod.mk.inj hxy).2
        | inr v =>
          let j := (finProdFinEquiv.symm v : Fin q × Fin t).1
          have H : g = (E.edge j).symm g := (Prod.mk.inj hxy).1
          exact (E.ne_self j g ((congrArg (E.edge j) H).trans ((E.edge j).apply_symm_apply g))).elim
      | inr u =>
        cases y with
        | inl v =>
          let j := (finProdFinEquiv.symm u : Fin q × Fin t).1
          have H : g = (E.edge j).symm g := (Prod.mk.inj hxy).1.symm
          exact (E.ne_self j g ((congrArg (E.edge j) H).trans ((E.edge j).apply_symm_apply g))).elim
        | inr v =>
          let i := (finProdFinEquiv.symm u : Fin q × Fin t).1
          let j := (finProdFinEquiv.symm v : Fin q × Fin t).1
          let l := (E.edge i).symm g
          have H : l = (E.edge j).symm g := (Prod.mk.inj hxy).1
          have he : E.edge i l = E.edge j l := by
            calc
              _ = g := (E.edge i).apply_symm_apply g
              _ = _ := ((congrArg (E.edge j) H).trans ((E.edge j).apply_symm_apply g)).symm
          exact congrArg Sum.inr (finProdFinEquiv.symm.injective
            (Prod.ext (E.unique l he) (Prod.mk.inj hxy).2))⟩

def axisNeighbors (E : CoupledLayout c q) (g : Fin c) : Coords c :=
  ∑ j : Fin q, axis (E.edge j g)

def multiMotion (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r) : ListOf r c :=
  Function.extend Q (fun p => (p.2.val:ℂ) • axisNeighbors E p.1) (fun _ => 0)

theorem multi_cross {a b : ℕ} (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (x : ListOf r a) (y : ListOf r b) (g : Fin c) (u v : Fin t) (hne : u ≠ v) :
    box (x (Q (g,u))) (y (Q (g,v))) (axisNeighbors E g) ∈
      thirdLimit x y (zbase Q) (multiMotion E Q) := by
  have H : (u.val:ℂ) ≠ (v.val:ℂ) := by
    intro h
    exact hne (Fin.ext (by exact_mod_cast h))
  refine crossed _ _ _ _ _ _ _ _ (sub_ne_zero.mpr H) ?_ ?_
  · unfold zbase
    rw [Q.injective.extend_apply,Q.injective.extend_apply]
  · unfold multiMotion
    rw [Q.injective.extend_apply,Q.injective.extend_apply,sub_smul]

#print axioms multiBlock
#print axioms multi_cross
end
end RectangularH3.Boundary.Matching
