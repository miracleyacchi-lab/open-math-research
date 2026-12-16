import OrbitSix38
import FluxTilt39

/-! Explicit six-row arithmetic for a small nonzero handoff. The strict
zero-weight obstruction is recorded, not silently changed to a hypothesis. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split
open scoped Nat
variable {b c m l K D s w : ℕ}

structure Prices (b c m K D l s w : ℕ) : Prop where
  hD : 1≤D
  hK : D+3≤K
  hb : b=K+D
  hm : m=b+D
  hc : c=m+l
  hs : 1≤s
  sl : s<l
  lm : l≤m
  kw : K*l=(D+2)*m+2*(m+1)+w
  hw : 0<w
  budget : w≤s*(D+1)
  fromA : w+s*(D+1)≤m+(D+1)
  fromH : w+3≤K+l
  head : K*s+2*(D+1)+(l-s)≤2*(m+1)+w
  tail : l+s≤m+1

variable (H : Prices b c m K D l s w)
include H

theorem critical (h : 3*(w+2)≤b+c+4) :
    expected 6 b c=3*m+1 ∧ m*(b+c+4)+2<2*b*c := by
  have hx : 2*b*c=m*(b+c+4)+(w+2) := by
    have hp := H.kw
    rw [H.hc,H.hm,H.hb]
    rw [H.hm,H.hb] at hp
    nlinarith only [hp]
  have hw := H.hw
  refine ⟨?_,by omega⟩
  unfold expected
  rw [show 6+b+c-2=b+c+4 by omega]
  have hd : 0<b+c+4 := by omega
  have ht : 6*b*c=(b+c+4)*(3*m)+3*(w+2) := by nlinarith only [hx]
  apply Nat.le_antisymm
  · apply (_root_.ceilDiv_le_iff_le_mul hd).mpr
    rw [Nat.mul_succ]
    omega
  by_contra! h
  have he := (_root_.ceilDiv_le_iff_le_mul hd).mp (show 6*b*c ⌈/⌉ (b+c+4)≤3*m by omega)
  omega

theorem local_rooms :
    ((D+1)+2)*(m+1)<K*l ∧
    K*l-((D+1)+2)*(m+1)+(D+1)*s≤2*m ∧
    (D+2)*m<K*(l-s) ∧
    (K-1)*(l-1)≤(D+2)*m+2*m := by
  have hd := H.hD
  have hk := H.hK
  have hb := H.hb
  have hm := H.hm
  have hz := H.hw
  have hw := H.kw
  have ha := H.fromA
  have hh := H.head
  have hH := H.fromH
  have h₀ : ((D+1)+2)*(m+1)=(D+2)*m+(m+D+3) := by ring
  have h₁ : (K-1)*(l-1)+l+K=K*l+1 := by
    have hl := H.sl
    have hx : (K-1)*(l-1)+(l-1)=K*(l-1) := by
      rw [←Nat.succ_mul,show (K-1).succ=K by omega]
    have hy : K*(l-1)+K=K*l := by
      rw [←Nat.mul_succ,show (l-1).succ=l by omega]
    omega
  rw [Nat.mul_comm (D+1) s,Nat.mul_sub K l s]
  omega

omit H in
theorem first_example (hD : 6≤D) :
    Strict 6 (3*D+2) (6*D+9) ∧
    expected 6 (3*D+2) (6*D+9)=12*D+7 ∧
    Prices (3*D+2) (6*D+9) (4*D+2) (2*D+2) D (2*D+7) 1 4 := by
  have h : Prices (3*D+2) (6*D+9) (4*D+2) (2*D+2) D (2*D+7) 1 4 := by
    constructor <;> first | omega | ring
  refine ⟨⟨by omega,by omega,by omega,?_⟩,?_,h⟩
  · unfold Upper
    omega
  · rw [(critical h (by omega)).1]
    omega

omit H in
theorem second_example (hD : 3≤D) :
    Strict 6 (3*D+9) (6*D+13) ∧
    expected 6 (3*D+9) (6*D+13)=12*D+28 ∧
    Prices (3*D+9) (6*D+13) (4*D+9) (2*D+9) D (2*D+4) 1 (D-2) := by
  have h : Prices (3*D+9) (6*D+13) (4*D+9) (2*D+9) D (2*D+4) 1 (D-2) := by
    constructor <;> first | omega | nlinarith [Nat.sub_add_cancel (show 2≤D by omega)]
  refine ⟨⟨by omega,by omega,by omega,?_⟩,?_,h⟩
  · unfold Upper
    omega
  · rw [(critical h (by omega)).1]
    omega

#print axioms critical
#print axioms local_rooms
#print axioms first_example
#print axioms second_example
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split

/-! The H-packet sends a selected set of derivative labels to B; its
ordinary A readings are not lost. All statements here are algebraic
implications about the actual slices and the two-parameter family. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split
noncomputable section
open OneSided
open scoped BigOperators
variable {a b c m r : ℕ}
variable (t : Fin m → ℂ) (u : ℕ) (y : Fin m → Fin b → ℂ)
    (A B : Fin a → ℂ) (S : Finset (Fin m)) (α : Fin m → Fin r → ℂ)
    (Z : Fin r → Fin c → ℂ) (W : Fin m → Fin c → ℂ) (e δ : ℂ) (F : Cube a b c)

def shifted (i : Fin m) :=
  if i∈S then (∑ j,α i j • Z j)+e • W i else W i

theorem shifted_eval (ha : ∀ j p,F A p (Z j)=0)
    (i : Fin m) (hi : i∈S) (p : Fin b → ℂ) :
    F A p (shifted S α Z W e i)=e*F A p (W i) := by
  simp [shifted,hi,ha]

theorem ordinary (ha : ∀ j p,F A p (Z j)=0) (he : e≠0) (i : Fin m)
    (hv : F A (y i) (shifted S α Z W e i)=0) : F A (y i) (W i)=0 := by
  by_cases hi : i∈S
  · rw [shifted_eval _ _ _ _ _ _ _ ha i hi] at hv
    exact (mul_eq_zero.mp hv).resolve_left he
  rw [shifted,if_neg hi] at hv
  exact hv

def scaled : Prop := ∀ i,∃ Q : Fin b → ℂ,∀ j,
  (if i∈S then
    (t j+t i)*F B (y j) (shifted S α Z W (e*δ) i)+δ*(diff u (t j) (t i)*F A (y j) (W i))
   else
    diff u (t j) (t i)*F A (y j) (W i)+e*((t j+t i)*F B (y j) (W i)))=read (y j) Q

theorem handoff (ha : ∀ j p,F A p (Z j)=0) (he : e≠0)
    (h : Mixed B A t u y (shifted S α Z W (e*δ)) e⁻¹ F) :
    scaled t u y A B S α Z W e δ F := by
  obtain ⟨M,hM⟩ := h
  intro i
  by_cases hi : i∈S
  · refine ⟨M i,fun j => ?_⟩
    rw [if_pos hi,←hM,shifted_eval _ _ _ _ _ _ _ ha i hi]
    field_simp
  refine ⟨e • M i,fun j => ?_⟩
  have hr : read (y j) (e • M i)=e*read (y j) (M i) := by
    simp only [read,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_left_comm]
  rw [if_neg hi,hr,←hM,shifted,if_neg hi]
  field_simp
  all_goals ring

theorem leading (h : scaled t u y A B S α Z W 0 0 F) :
    (∀ i,i∉S → ∃ Q : Fin b → ℂ,∀ j,
      diff u (t j) (t i)*F A (y j) (W i)=read (y j) Q) ∧
    (∀ i,i∈S → ∃ Q : Fin b → ℂ,∀ j,
      (t j+t i)*F B (y j) (∑ z,α i z • Z z)=read (y j) Q) := by
  constructor
  · intro i hi
    obtain ⟨Q,hQ⟩ := h i
    exact ⟨Q,fun j => by simpa [hi] using hQ j⟩
  intro i hi
  obtain ⟨Q,hQ⟩ := h i
  exact ⟨Q,fun j => by simpa [shifted,hi] using hQ j⟩

theorem impulse (v : Fin c → ℂ) (i : Fin m) (hi : t i=0)
    (o : Fin b → Fin m) (ho : ∀ j,t (o j)=0)
    (hy : Submodule.span ℂ (Set.range (fun j => y (o j)))=⊤)
    (h : ∃ Q : Fin b → ℂ,∀ j,(t j+t i)*F B (y j) v=read (y j) Q) :
    ∀ j,t j=1 → F B (y j) v=0 := by
  obtain ⟨Q,hQ⟩ := h
  have hq : Q=0 := read_span _ hy Q (fun j => by rw [←hQ,ho,hi,zero_add,zero_mul])
  intro j hj
  simpa [hj,hi,hq,read] using hQ j

#print axioms ordinary
#print axioms handoff
#print axioms leading
#print axioms impulse
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split
