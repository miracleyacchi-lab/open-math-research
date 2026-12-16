import PairSignal30
import BinLock28

/-! Simultaneous synthesis of every polynomial-bin signal by the two
monomial perturbations. All leakage is removed at the same scale. -/
namespace RectangularH3.Four.Bins.PairData
noncomputable section
open scoped BigOperators Classical
variable {k l m D δ : ℕ} (H : PairData k l m D δ)

def transmit (i : Fin D) (z : ℂ) (A B : H.Seat → ℂ) :=
  ∑ s, (H.pulseA i s z * A s + H.pulseB i s z * B s)

theorem add_signals {J : Type} [Fintype J] (A B : J → H.Seat → ℂ) (i : Fin D) (z : ℂ) :
    H.transmit i z (∑ j, A j) (∑ j, B j) = ∑ j, H.transmit i z (A j) (B j) := by
  simp only [transmit,Finset.sum_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]

theorem cancel (C : Fin D → ℂ) :
    ∃ B : H.Seat → ℂ, ∀ (i : Fin D) (z : ℂ), ∑ s, H.pulseB i s z * B s = C i := by
  let x (j : Fin D) := H.slot j 2 (by decide) (H.slot2 j)
  refine ⟨fun s => ∑ j, if s=x j then C j else 0,fun i z => ?_⟩
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hv (j : Fin D) : H.pulseB i (x j) z = if i=j then 1 else 0 := by
    simpa only [Nat.sub_self,pow_zero] using H.slotB i j 2 (by decide) le_rfl z
  simp [mul_ite,hv]

theorem basis (j : Fin D) (r : ℕ) (hr : r<width k l m j.val) :
    ∃ A B : H.Seat → ℂ, ∀ (i : Fin D) (z : ℂ),
      H.transmit i z A B = if i=j then z^(r+offset m l j.val) else 0 := by
  have hb := H.offset_size j.val (by omega)
  by_cases h : r=0
  · subst r
    let w := 2-offset m l j.val
    have hw : 0<w := by unfold w;omega
    have h2 : w≤2 := by unfold w;omega
    let x := H.slot j w hw (by have := H.slot2 j;omega)
    refine ⟨0,fun s => if s=x then 1 else 0,fun i z => ?_⟩
    have he := H.slotB i j w hw h2 z
    rw [show 2-w=offset m l j.val by unfold w;omega] at he
    simpa [transmit,x,mul_ite] using he
  · let w := m/l+2-(r+offset m l j.val)
    have hw : 0<w := by unfold w;omega
    have hu : w+offset m l j.val≤m/l+1 := by unfold w;omega
    let x := H.slot j w hw hu
    obtain ⟨B,hB⟩ := H.cancel (fun i => -H.pulseA i x 0)
    refine ⟨fun s => if s=x then 1 else 0,B,fun i z => ?_⟩
    rw [transmit,Finset.sum_add_distrib,hB]
    have he (u : ℂ) : H.pulseA i x u =
        if i=j then u^(r+offset m l j.val) else H.pulseA i x 0 := by
      rw [H.slotA i j w hw hu u,show m/l+2-w=r+offset m l j.val by unfold w;omega]
    have hz : (0 : ℂ)^(r+offset m l j.val)=0 := zero_pow (by omega)
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [he z]
    by_cases hi : i=j
    · rw [if_pos hi,he 0,if_pos hi,hz,neg_zero,add_zero,if_pos hi]
    · rw [if_neg hi,add_neg_cancel,if_neg hi]

def weight (m l j : ℕ) (p : Fin k) : ℂ :=
  if start m l j≤p.val ∧ p.val≤start m l (j+1) then 1 else 0

def value (m l j : ℕ) (z : ℂ) (p : Fin k) := weight m l j p * z^degree m l j p

theorem column (p : Fin k) :
    ∃ A B : H.Seat → ℂ, ∀ (i : Fin D) (z : ℂ), H.transmit i z A B =
      z^offset m l i.val * (weight m l i.val p * z^degree m l i.val p) := by
  have hx (j : Fin D) : ∃ A B : H.Seat → ℂ, ∀ (i : Fin D) (z : ℂ),
      H.transmit i z A B = if i=j then
        z^offset m l i.val * (weight m l i.val p * z^degree m l i.val p) else 0 := by
    by_cases ht : start m l j.val ≤ p.val ∧ p.val ≤ start m l (j.val+1)
    · obtain ⟨A,B,hAB⟩ := H.basis j (degree m l j.val p) (by
        have he := H.width_eq j.val (by omega)
        unfold degree
        omega)
      refine ⟨A,B,fun i z => ?_⟩
      rw [hAB]
      by_cases h : i=j
      · subst i
        simp [weight,ht,pow_add,mul_comm]
      · rw [if_neg h,if_neg h]
    · refine ⟨0,0,fun i z => ?_⟩
      by_cases h : i=j
      · subst i
        simp [transmit,weight,ht]
      · simp [transmit,h]
  choose A B h using hx
  refine ⟨∑ j, A j,∑ j, B j,fun i z => ?_⟩
  rw [H.add_signals A B i z]
  simp [h]

#print axioms cancel
#print axioms basis
#print axioms column
end
end RectangularH3.Four.Bins.PairData

/-! The paired tail system is driven by actual projected divided
differences, with a single scalar for the subsequent openness argument. -/
namespace RectangularH3.Four.Bins.PairData
noncomputable section
open scoped BigOperators Classical
open Shape (read)
variable {k l m D δ : ℕ} (H : PairData k l m D δ)
variable (t : Fin (m-δ) → ℂ) (hi : Function.Injective t)

def derivative (j : Fin D) (x : ℂ) (A B : H.Seat → ℂ) : ℂ :=
  ∑ i, row t (H.marker j) i * (diff (m/l+3) (t i) x * read (H.middle t i) A +
    diff 3 (t i) x * read (H.middle t i) B)

include hi in
theorem extract (j : Fin D) (x : ℂ) (A B : H.Seat → ℂ) :
    H.derivative t j x A B = H.transmit j x A B := by
  have hq := H.qpos
  have hb := H.lead_big j
  rw [← H.marker_val] at hb
  simp only [derivative,Shape.read,Finset.mul_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [pulseA,pulseB,←completed t hi _ _ _ _ (by omega),←completed t hi _ _ _ _ (by omega),
    Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by rw [middle];ring)

variable [NeZero (m-δ)]

def arm (j : ℕ) (p : Fin k) (s : H.Seat) := weight m l j p * direct t (degree m l j p) s.val

omit [NeZero (m-δ)] in
include H in
theorem bounded (j : ℕ) (hj : j<D+2) (p : Fin k) (hp : weight m l j p≠0) :
    degree m l j p < width k l m j := by
  have hw := H.width_eq j hj
  unfold weight at hp
  split at hp
  · unfold degree
    omega
  · contradiction

include hi in
theorem direct_eval (j : ℕ) (hj : j<D+2) (p : Fin k) (i : Fin (m-δ)) :
    read (H.middle t i) (H.arm t j p)=col t i 0 * value m l j (t i) p := by
  have hq := H.qpos
  by_cases hp : weight m l j p=0
  · simp [Shape.read,arm,value,hp]
  have hd := H.bounded j hj p hp
  have hs : ∑ s : H.Seat, col t i s.val * direct t (degree m l j p) s.val =
      ∑ s, col t i s * direct t (degree m l j p) s := by
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro s hx
      have hs' : s∈Set.range H.marker := by
        by_contra hn
        exact hx ⟨⟨s,hn⟩,rfl⟩
      obtain ⟨r,rfl⟩ := hs'
      have hb := H.direct_guard r j hj
      rw [← H.marker_val] at hb
      rw [direct_tri t hi _ _ (by omega),if_neg (by omega),mul_zero]
    · intro s
      rfl
  simp only [direct,recover t hi] at hs
  rw [Shape.read,value]
  refine Eq.trans ?_ (show weight m l j p * (∑ s : H.Seat,
      col t i s.val * direct t (degree m l j p) s.val) =
      col t i 0 * (weight m l j p * t i ^ degree m l j p) by
    simp only [direct]
    rw [hs];ring)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by rw [middle,arm];ring)

include hi in
theorem silent (r : Fin D) (x : ℂ) (j : ℕ) (hj : j<D+2) (p : Fin k)
    (u : ℕ) (hu : u≤m/l+3) (s : H.Seat) :
    pulse u (H.marker r) s.val x * H.arm t j p s = 0 := by
  by_cases hp : weight m l j p=0
  · simp [arm,hp]
  have hd := H.bounded j hj p hp
  have hb := H.direct_guard r j hj
  rw [← H.marker_val] at hb
  by_cases hs : s.val.val<width k l m j
  · rw [pulse,if_neg (by omega),zero_mul]
  · rw [arm,direct_tri t hi _ _ (by omega),if_neg (by omega),mul_zero,mul_zero]

include hi in
theorem realize :
    ∃ A B : Fin k → H.Seat → ℂ, ∀ (a : ℂ) (i : Fin D) (x : ℂ) (p : Fin k),
      H.derivative t i x (H.arm t D p + a • A p) (H.arm t (D+1) p + a • B p) =
        a * x^offset m l i.val * value m l i.val x p := by
  have hq := H.qpos
  choose A B h using H.column
  refine ⟨A,B,fun a i x p => ?_⟩
  rw [H.extract t hi, value,mul_assoc,←h p i x,transmit,transmit,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,pulseA,pulseB]
  rw [H.silent t hi i x D (by omega) p _ le_rfl s,
      H.silent t hi i x (D+1) (by omega) p _ (by omega) s]
  ring

#print axioms extract
#print axioms direct_eval
#print axioms silent
#print axioms realize
end
end RectangularH3.Four.Bins.PairData
