import OddOld
import OddCore
namespace RectangularH3.ShortJoint
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {b k c r : ℕ}
abbrev OldVars (b k c : ℕ) := SharedLabel b k × (SharedV k ⊕ (Fin b ⊕ Fin c))
def ox : SharedLabel b k → SharedV k → MvPolynomial (OldVars b k c) ℂ :=
  fun t i => X (t,.inl i)
def oy : SharedLabel b k → Fin b → MvPolynomial (OldVars b k c) ℂ :=
  fun t j => X (t,.inr (.inl j))
def oz : SharedLabel b k → Fin c → MvPolynomial (OldVars b k c) ℂ :=
  fun t l => X (t,.inr (.inr l))
def oldCoords (x : SharedLabel b k → SharedV k → ℂ) (y : SharedLabel b k → Fin b → ℂ)
    (z : SharedLabel b k → Fin c → ℂ) : OldVars b k c → ℂ :=
  fun (t,v) => v.elim (x t) (Sum.elim (y t) (z t))
@[simp] theorem ox_eval (x : SharedLabel b k → SharedV k → ℂ) (y) (z : SharedLabel b k → Fin c → ℂ) :
    ev (oldCoords x y z) ox = x := by funext t i; simp [ev,ox,oldCoords]
@[simp] theorem oy_eval (x : SharedLabel b k → SharedV k → ℂ) (y) (z : SharedLabel b k → Fin c → ℂ) :
    ev (oldCoords x y z) oy = y := by funext t i; simp [ev,oy,oldCoords]
@[simp] theorem oz_eval (x : SharedLabel b k → SharedV k → ℂ) (y) (z : SharedLabel b k → Fin c → ℂ) :
    ev (oldCoords x y z) oz = z := by funext t i; simp [ev,oz,oldCoords]

theorem old_witness (hb : 2 ≤ b) (h : ComplexSpan (2*k+1) b c r)
    (E : SharedLabel b k ≃ Fin r) :
    ∃ x : SharedLabel b k → SharedV k → ℂ, ∃ y : SharedLabel b k → Fin b → ℂ, ∃ z,
      LocalSpan x (coreY y) (coreZ (C := Fin c) z) := by
  let I : SharedV k ≃ Fin (2*k+1) := Fintype.equivFinOfCardEq
    (by simp [SharedV,Nat.mul_comm])
  obtain ⟨x₀,y₀,z₀,h₀⟩ := h
  let x t i := x₀ (E t) (I i)
  let y t j := y₀ (E t) j
  let z t l := z₀ (E t) l
  have hc : ∃ p : OldVars b k c → ℂ, LocalSpan (N := Empty) (ev p ox)
      (swapLabels (fun t : Empty ⊕ SharedLabel b k => ev p oy (Sum.elim Empty.elim id t)))
      (swapLabels (fun t : Empty ⊕ SharedLabel b k => ev p oz (Sum.elim Empty.elim id t))) := by
    refine ⟨oldCoords x y z,?_⟩
    simp only [ox_eval,oy_eval,oz_eval]
    intro T
    obtain ⟨u,v,w,hu⟩ := h₀ (fun i j l => T (I.symm i) j l)
    refine ⟨Sum.elim (fun t i => u (E t) (I i)) Empty.elim,
      fun t => v (E t),fun t => w (E t),?_⟩
    intro i j l
    have hh := hu (I i) j l
    rw [← Equiv.sum_comp E] at hh
    simpa [swapLabels,Sum.swap,x,y,z,Fintype.sum_sum_type,Finset.sum_add_distrib,add_assoc] using hh
  have hd : ∃ p : OldVars b k c → ℂ, Function.Surjective ((projM ox oy).map (eval p)).mulVec := by
    let π := finRotate b
    refine ⟨oldCoords sharedZ (sharedY π) (fun _ _ => 0), (projM_iff _ _ _).mp ?_⟩
    simpa using (shared_surj (k:=k) π (rotate_no_fix hb))
  obtain ⟨p,hc,hd⟩ := old_joint ox oy oz hc hd
  refine ⟨ev p ox,ev p oy,ev p oz,core_slot _ _ _ ?_ ((projM_iff _ _ _).mpr hd)⟩
  intro T
  obtain ⟨u,v,w,hw⟩ := hc T
  refine ⟨fun t => u (.inl t),v,w,?_⟩
  intro i j l
  simpa [swapLabels,Sum.swap,Fintype.sum_sum_type,Finset.sum_add_distrib,add_assoc] using hw i j l
#print axioms old_witness
end
end RectangularH3.ShortJoint
