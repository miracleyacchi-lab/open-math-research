import MatchingMultiLayout

namespace RectangularH3.Boundary.Matching
open RectangularH3.Packet
noncomputable section

variable {a b c r t q : ℕ}

def multiDonorBlock (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (g : Fin c) : Fin t ⊕ Fin q × Fin t ↪ Fin r :=
  let f : Fin t ⊕ Fin q × Fin t → Fin c × Fin t :=
    Sum.elim (fun k => (g,k)) (fun p => (E.edge p.1 g,p.2))
  ⟨fun p => Q (f p),by
    intro x y h
    have hxy := Q.injective h
    cases x with
    | inl u =>
      cases y with
      | inl v => exact congrArg Sum.inl (Prod.mk.inj hxy).2
      | inr v => exact (E.ne_self v.1 g (Prod.mk.inj hxy).1.symm).elim
    | inr u =>
      cases y with
      | inl v => exact (E.ne_self u.1 g (Prod.mk.inj hxy).1).elim
      | inr v => exact congrArg Sum.inr (Prod.ext (E.unique g (Prod.mk.inj hxy).1) (Prod.mk.inj hxy).2)⟩

def donorLift (E : CoupledLayout c q) (g : Fin c) (w : Coords b) :
    ((Fin q × Fin a) → ℂ) →ₗ[ℂ] Ambient a b c where
  toFun u := ∑ j : Fin q, box (fun i => u (j,i)) w (axis (E.edge j g))
  map_add' := by
    intro u v
    funext i
    simp only [Finset.sum_apply,Pi.add_apply,box,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro d u
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,box,
      Finset.mul_sum,mul_assoc]

theorem donorLift_common (E : CoupledLayout c q) (g : Fin c) (w : Coords b) (v : Coords a) :
    donorLift E g w (fun ji => v ji.2)=box v w (axisNeighbors E g) := by
  funext i
  simp only [donorLift,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,box,axisNeighbors,
    Finset.mul_sum]

theorem donorLift_private (E : CoupledLayout c q) (g : Fin c) (w : Coords b)
    (j : Fin q) (v : Coords a) :
    donorLift E g w (fun ji => if ji.1=j then v ji.2 else 0)
      = box v w (axis (E.edge j g)) := by
  funext p
  simp only [donorLift,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,box,ite_mul,zero_mul]
  simp

theorem multi_cross_including_radial (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (x : ListOf r a) (y : ListOf r b) (g : Fin c) (u v : Fin t) :
    box (x (Q (g,u))) (y (Q (g,v))) (axisNeighbors E g) ∈
      thirdLimit x y (zbase Q) (multiMotion E Q) := by
  by_cases he : u=v
  · subst v
    exact ordinary _ _ _ _ _ _
  · exact multi_cross _ _ _ _ _ _ _ he

theorem receiver_right_basis (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (x : ListOf r a) (y : ListOf r b) (g : Fin c) (j : Fin q) (u : Fin t)
    (w : Coords b) :
    box (x (Q (E.edge j g,u))) w (axis (E.edge j g)) ∈
      thirdLimit x y (zbase Q) (multiMotion E Q) := by
  have H := owner_right x y (zbase Q) (multiMotion E Q) (Q (E.edge j g,u)) w
  have HZ : zbase Q (Q (E.edge j g,u))=axis (E.edge j g) :=
    Q.injective.extend_apply _ _ _
  rwa [HZ] at H

#print axioms donorLift_common
#print axioms donorLift_private
#print axioms multi_cross_including_radial
#print axioms receiver_right_basis
end
end RectangularH3.Boundary.Matching
