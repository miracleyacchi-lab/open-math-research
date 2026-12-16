import AxisMultiControl
import AxisGraphDirect
import AxisFreeBlocks
import OverlapLift

/-! Multirow local blocks from literal coloured normal charts. -/
namespace RectangularH3.AxisGraph
open Gale
noncomputable section

variable {I B A G : Type} [Fintype I] [Fintype B] [Fintype A] [Fintype G]
variable [DecidableEq B] [DecidableEq A] [DecidableEq G]
variable (s : I ↪ B) (p : B ⊕ A → G) (r : G → B)
variable {a b d h n R : ℕ}

theorem multi_of_slots (hc : MultiCapacity (realMarks s A) p h) :
    ∃ M : Fin h → I → ℂ, ∃ x : Label p r → Row A → ℂ, ∃ y : Label p r → B → ℂ,
      GaleDirect (labelMarks s p r) M x y := by
  let e := Fintype.equivFin (B ⊕ A)
  let v (q : B ⊕ A) : ℂ := ((e q).val+1 : ℕ)
  have hv : Function.Injective v := fun _ _ h =>
    e.injective (Fin.ext (Nat.succ.inj (Nat.cast_injective h)))
  have hn (q : B ⊕ A) : v q ≠ 0 := by
    intro h
    exact Nat.succ_ne_zero _ (Nat.cast_injective (show ((e q).val+1 : ℕ) = ((0 : ℕ) : ℂ) from
      h.trans Nat.cast_zero.symm))
  obtain ⟨w,M,hw⟩ := simultaneous_rows _ _ v h hv hn hc
  refine ⟨M,left p r v w,right p r,?_⟩
  intro F hF hsum t
  apply ann_zero_of_base hv (hF t)
  intro g
  apply hw g (fun i => F i (r g) none) _ (fun k => hsum k (r g) none) _ t
  · intro i hi
    change p (.inl (s i)) = g at hi
    rw [← hi, ← base_eq (i:=s i) (hF i) (s i)]
    exact mark_zero (i:=s i) (hF i) _
  · intro k q hq
    refine Eq.trans ?_ (hsum k (read p r q).1 (read p r q).2)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hq,mul_assoc,read_eq (i:=s i) hv (hF i)]
    rfl

theorem block_of_slots (ha : 4 ≤ a) (hdb : d+1 ≤ b) (hR : a*b=R+(L a b+d))
    (m : Fin n ↪ Fin b) (P : Fin b ⊕ Fin (a-3) → Fin (d+1)) (rep : Fin (d+1) → Fin b)
    (hr : ∀ g, P (.inl (rep g)) = g)
    (hc : MultiCapacity (realMarks m (Fin (a-3))) P h) :
    Block a b R n h := by
  obtain ⟨M,x,y,H⟩ := multi_of_slots m P rep hc
  let e : Fin R ≃ Label P rep := Fintype.equivOfCardEq (by
    rw [label_card P rep hr,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    have he : (a-3)*(b-1) + a + 3*b = a*b+3 := by
      calc
        _ = (a-3)*(b-1) + ((a-3)+3) + 3*((b-1)+1) :=
          congrArg₂ (· + ·) (congrArg ((a-3)*(b-1) + ·) (show a = a-3+3 by omega))
            (congrArg (3 * ·) (show b = b-1+1 by omega))
        _ = ((a-3)+3)*((b-1)+1)+3 := by ring
        _ = _ := by rw [Nat.sub_add_cancel (show 3 ≤ a by omega),
          Nat.sub_add_cancel (show 1 ≤ b by omega)]
    unfold L at hR
    omega)
  let f : Fin a ≃ Row (Fin (a-3)) := Fintype.equivOfCardEq (by
    simp only [Row,Fintype.card_option,Fintype.card_fin]
    omega)
  intro u
  let l := labelMarks m P rep
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ u) l
    (e.injective.comp u.injective) l.injective
  let z := e.trans σ
  have ht : z.symm ∘ l = u := funext fun i => z.symm_apply_eq.mpr (hσ i).symm
  refine ⟨M,fun i j => x (z i) (f j),fun i j => y (z i) j,?_⟩
  rw [← ht]
  exact gale_relabel f (Equiv.refl _) z H

#print axioms multi_of_slots
#print axioms block_of_slots
end
end RectangularH3.AxisGraph
