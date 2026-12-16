import MidCropGlue
import MidMaskGate

namespace RectangularH3.Packet.Crop
open Shift Rotor AllMask

variable {a b c f q s codes : ℕ} {idx : ℕ → ℕ}

theorem grid_rot (ha : 4≤a) (hc : 0<c) (h : test a b c f q s codes idx = true) :
    GridSpan a b c (expected a b c) := by
  let _ : NeZero a := ⟨by omega⟩
  let p := (s+a-f)%a
  obtain ⟨H,HT⟩ := Bool.and_eq_true_iff.mp h
  simp only [legal,Bool.and_eq_true,Nat.blt_eq,bne_iff_ne,beq_iff_eq,and_assoc] at H
  obtain ⟨hf,hf',hq,hq',hp,hp',hs,hs',hsp,hsq,hpq,hstep⟩ := H
  let F : Fin a := ⟨f,hf'⟩
  let Q : Fin a := ⟨q,hq'⟩
  let P : Fin a := ⟨p,hp'⟩
  let S : Fin a := ⟨s,hs'⟩
  let σ := Equiv.addRight F
  let μ := Equiv.addRight Q
  let τ := Equiv.addRight S
  have hstep' : P+F=S := Fin.ext (by rw [Fin.val_add]; exact hstep)
  have hpre (i : Fin a) : σ.symm (τ i)=i+P := by
    apply σ.injective
    rw [σ.apply_symm_apply]
    change i+S=i+P+F
    rw [add_assoc,hstep']
  have diff (i x y : Fin a) (hne : x.val≠y.val) : i+x≠i+y :=
    fun he => hne (congrArg Fin.val (add_left_cancel he))
  have nonzero (i x : Fin a) (hx : 0<x.val) : i+x ≠ i := by
    have hdiff := diff i x 0 (by rw [Fin.val_zero]; omega)
    rwa [add_zero] at hdiff
  let r := Atlas.rank a b c
  have hr : expected a b c=r := by rw [expected,Nat.ceilDiv_eq_add_pred_div]; rfl
  rw [hr]
  have hbody (i : Fin a) := Bool.and_eq_true_iff.mp (Atlas.every_ok HT i.val i.isLt)
  refine permuted (fun i : Fin a => mass a r i.val) (fun i => mask codes i.val)
    (fun i => degree a b r f i.val) (fun i => idx (6*i.val)) (fun i => idx (6*i.val+1))
    (fun i => idx (6*i.val+2)) (fun i => idx (6*i.val+3))
    (fun i => idx (6*i.val+4)) (fun i => idx (6*i.val+5)) σ μ τ (count_sum (by omega) r) hc ?_ ?_ ?_ ?_
  · intro i
    exact nonzero i F hf
  · intro i
    rw [hpre]
    exact ⟨diff i S P hsp,diff i S Q hsq,nonzero i S hs,
      diff i P Q hpq,nonzero i P hp,nonzero i Q hq⟩
  · intro i
    exact (hbody i).1
  intro i
  rw [hpre]
  exact (hbody i).2

#print axioms grid_rot
end RectangularH3.Packet.Crop
