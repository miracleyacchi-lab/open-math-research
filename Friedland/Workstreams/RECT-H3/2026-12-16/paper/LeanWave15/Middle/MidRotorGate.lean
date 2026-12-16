import MidRotorAtlas
import PacketShiftGate
import Mathlib.Algebra.Group.Fin.Basic
import MatchingCovers

/-! Any three shifts on the same cyclic order are permitted when the
four participants are pairwise distinct. The final proof uses the
genuine common tangent specialization of Shift.permuted. -/
namespace RectangularH3.Packet.Rotor
open Shift

variable {a b c r f q p s code : ℕ}

theorem sound_tick {i : ℕ} (ht : tickRot a b c r f q p s code i = true) :
    Body b (mass a r i) (mass a r (stepBy a f i)) (redSize code i)
      (blueSize a r code i) (monoSize code i) (degree a b r f i) ∧
    Window b c r (mass a r (stepBy a s i)) (mass a r (stepBy a p i))
      (degree a b r f (stepBy a q i)) (redSize code (stepBy a q i))
      (blueSize a r code (stepBy a q i)) (monoSize code (stepBy a q i))
      (degree a b r f i) (redSize code i) (blueSize a r code i) := by
  simpa only [tickRot,bodyOK,windowOK,fitsOK,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,Nat.ble_eq,Nat.lt_iff_add_one_le,and_assoc,Body,Window,Fits] using ht

theorem grid_rot (ha : 4≤a) (hc : 0<c) (h : checkRot a b c f q p s code = true) :
    GridSpan a b c (expected a b c) := by
  let _ : NeZero a := ⟨by omega⟩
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
  have hbody (i : Fin a) := sound_tick (Atlas.every_ok HT i.val i.isLt)
  apply permuted (fun i : Fin a => mass a r i.val) (fun i => redSize code i.val)
    (fun i => blueSize a r code i.val) (fun i => monoSize code i.val)
    (fun i => degree a b r f i.val) σ μ τ (count_sum (by omega) r) hc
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

theorem grid_probe (ha : 4≤a) (hb : 4≤b) (hc : 0<c)
    (hz : probe a b c code = true) : GridSpan a b c (expected a b c) := by
  unfold probe at hz
  split at hz
  · exact grid_rot ha hc hz
  have he : expected a b c = expected b a c := by
    rw [expected,expected,Nat.mul_comm a b,Nat.add_comm a b]
  rw [he]
  exact Boundary.Matching.swap_first (grid_rot hb hc hz)

theorem grid_row {data : List ℕ} (hs : Strict a b c)
    (hl : L a b+5≤c) (hu : c+6≤2*L a b)
    (h : certified a b data) (hm : pick data (c-(a+b+3)) ≠ 0) :
    GridSpan a b c (expected a b c) := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  unfold L at hl hu
  exact grid_probe ha (ha.trans hb) (by omega)
    (apply_plan (by omega) (by omega) h hm)

#print axioms grid_rot
#print axioms grid_row
end RectangularH3.Packet.Rotor
