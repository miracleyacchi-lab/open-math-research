import MidSplitGlue
import MidSplitData
import MidFlowTest
import PacketShiftGate
import Mathlib.Algebra.Group.Fin.Basic
import MatchingCovers

/-! Any four shifts on the same cyclic order are permitted when the
five participants are pairwise distinct. The final proof uses the
genuine common tangent specialization of Split.permuted. -/
namespace RectangularH3.Packet.Split
open Shift Rotor

variable {a b c r f q p s u code : ℕ}

theorem grid_rot (ha : 4≤a) (hc : 0<c) (h : Split.check a b c f q p s u code = true) :
    GridSpan a b c (expected a b c) := by
  let _ : NeZero a := ⟨by omega⟩
  simp only [Split.check,legal,Bool.and_eq_true,Nat.blt_eq,bne_iff_ne,beq_iff_eq,and_assoc] at h
  obtain ⟨hf,hf',hq,hq',hp,hp',hs,hs',hsp,hsq,hpq,hstep,hu,hu',hup,hus,huq,HT⟩ := h
  let F : Fin a := ⟨f,hf'⟩
  let Q : Fin a := ⟨q,hq'⟩
  let P : Fin a := ⟨p,hp'⟩
  let S : Fin a := ⟨s,hs'⟩
  let V : Fin a := ⟨u,hu'⟩
  let ν := Equiv.addRight V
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
  apply Split.permuted (fun i : Fin a => mass a r i.val)
    (fun i => active a r code i.val) (fun i => extra code i.val)
    (fun i => off code i.val) (fun i => size code i.val)
    (fun i => Rotor.degree a b r f i.val) σ μ τ ν (count_sum (by omega) r) hc
  · intro i
    exact nonzero i F hf
  · intro i
    rw [hpre]
    exact ⟨⟨diff i S P hsp,diff i S Q hsq,nonzero i S hs,
      diff i P Q hpq,nonzero i P hp,nonzero i Q hq⟩,
      diff i V S hus,diff i V P hup,diff i V Q huq,nonzero i V hu⟩
  · intro i
    exact (hbody i).1
  intro i
  rw [hpre]
  exact (hbody i).2

theorem grid_probe (ha : 4≤a) (hb : 4≤b) (hc : 0<c)
    (hz : probe a b c code = true) : GridSpan a b c (expected a b c) := by
  unfold probe at hz
  split at hz
  · exact grid_rot ha hc hz
  have he : expected a b c = expected b a c := by
    rw [expected,expected,Nat.mul_comm a b,Nat.add_comm a b]
  rw [he]
  exact Boundary.Matching.swap_first (grid_rot hb hc hz)

def Keys (a b c : ℕ) : Prop := Flow.InList data0 a b c

theorem grid_keys (hs : Strict a b c) (h : Keys a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨z,hz,rfl,rfl,rfl⟩ := h
  have ha := hs.first
  have hb := ha.trans hs.ordered₁
  have hc : 0<z/4096%256 := by have := hs.ordered₂; omega
  have hp := List.all_eq_true.mp verified0 z hz
  exact grid_probe ha hb hc hp

#print axioms grid_probe
#print axioms grid_keys
end RectangularH3.Packet.Split
