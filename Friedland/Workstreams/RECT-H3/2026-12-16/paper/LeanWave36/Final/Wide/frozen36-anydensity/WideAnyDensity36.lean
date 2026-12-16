import WideAllRates36
import WideExactRates36
import WideReducedRate36

/-! No rational density above one is missing from the actual
zero-slack locus of the all-rate theorem. This is symbolic, not a
search over instances or a claim that each such locus is exhausted. -/
namespace RectangularH3.Wide29.AnyDensity
open Packet.Multi.Spare
variable {p q u t a b c R : ℕ}

def A (q u : ℕ) := q*u+2
def B (q p t : ℕ) := q*(p*t)
def D (q p u : ℕ) := q*A q u-p
def N (q p u t : ℕ) := D q p u*t-u

theorem upper_id (ha : 1≤a) (hb : 1≤b) :
    Upper a b+a+b=a*b+1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
  unfold Upper
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  ring

theorem shape (hq : 0<q) (hp : q<p) (hu : 2*p≤u) (ht : u<t) :
    Strict (A q u) (B q p t) (q*N q p u t) ∧
    L (A q u) (B q p t)<q*N q p u t ∧
    A q u+B q p t+q*N q p u t-2=q*(q*A q u)*t ∧
    2*q*p+2≤A q u := by
  let a := A q u
  let b := B q p t
  let n := N q p u t
  let d := D q p u
  have h₁ := Nat.le_mul_of_pos_left u hq
  have h₂ := Nat.le_mul_of_pos_left a hq
  have h₃ := Nat.mul_le_mul_right t (show 2≤p by omega)
  have h₄ := Nat.mul_le_mul_left q (show u+2≤p*t by omega)
  rw [Nat.mul_add] at h₄
  have ha : 4≤a := by unfold a A;omega
  have hb : a≤b := by unfold a b A B;omega
  have hd : p+2≤d := by
    change p+2≤q*a-p
    have h₀ : 2*p+2≤a := by unfold a A;omega
    omega
  have hd' : d+p=q*a := by
    change q*a-p+p=q*a
    have h₀ : 2*p+2≤a := by unfold a A;omega
    omega
  have h₅ := Nat.mul_le_mul_right t hd
  rw [Nat.add_mul] at h₅
  have hn : n+u=d*t := Nat.sub_add_cancel (show u≤d*t by omega)
  have hL : a+b-2=q*(u+p*t) := by
    rw [Nat.mul_add]
    unfold a b A B;omega
  have hc : a+b-2<q*n := by
    rw [hL]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hq
  have he : a+b+q*n-2=q*(q*a)*t := by
    calc
      _ = a+b-2+q*n := by omega
      _ = q*(n+u+p*t) := by rw [hL];ring
      _ = q*(q*a)*t := by rw [hn,←Nat.add_mul,hd'];ring
  have h₆ : 2≤q*a*t := by
    have := Nat.le_mul_of_pos_right (q*a) (show 0<t by omega)
    omega
  have h₇ := Nat.mul_le_mul_left (q*a*t) hp
  rw [Nat.mul_succ,show q*a*t*q=q*(q*a)*t by ring,
    show q*a*t*p=a*b by unfold b B;ring] at h₇
  have h₈ := upper_id (by omega : 1≤a) (by omega : 1≤b)
  have h₉ := Nat.mul_le_mul_left q hu
  rw [Nat.mul_left_comm q 2,←Nat.mul_assoc 2 q p] at h₉
  exact ⟨⟨ha,hb,by change b<q*n;omega,by change q*n<Upper a b;omega⟩,
    hc,he,by unfold A;omega⟩

theorem rational_grid (hq : 0<q) (hp : q<p) (hcop : Nat.Coprime q p)
    (hu : 2*p≤u) (ht : u<t) :
    Strict (A q u) (B q p t) (q*N q p u t) ∧
    L (A q u) (B q p t)<q*N q p u t ∧
    expected (A q u) (B q p t) (q*N q p u t)=p*N q p u t ∧
    rateDen (A q u) (B q p t) (q*N q p u t)=q ∧
    GridSpan (A q u) (B q p t) (q*N q p u t) (p*N q p u t) := by
  obtain ⟨H,hL,hD,hA⟩ := shape hq hp hu ht
  have he : expected (A q u) (B q p t) (q*N q p u t)=p*N q p u t := by
    apply exact_critical H
    rw [hD]
    unfold B;ring
  have hr : q*expected (A q u) (B q p t) (q*N q p u t)=p*(q*N q p u t) :=
    by rw [he];ring
  refine ⟨H,hL,he,?_,?_⟩
  · let n := N q p u t
    let r := rateDen (A q u) (B q p t) (q*N q p u t)
    have hn : 0<n := by
      have h := H.ordered₂
      by_contra! hz
      rw [show N q p u t=0 by exact Nat.eq_zero_of_le_zero hz,Nat.mul_zero] at h
      omega
    have h₁ : r∣q := (rate_dvd H).mp ⟨p,by rw [hr,Nat.mul_comm]⟩
    obtain ⟨k,hk⟩ := (rate_dvd (r:=r) H).mpr (dvd_refl r)
    rw [he] at hk
    have h₂ : r*p=q*k := by
      apply Nat.eq_of_mul_eq_mul_right hn
      calc
        _ = r*(p*N q p u t) := by unfold n;ring
        _ = _ := by rw [hk];unfold n;ring
    exact Nat.dvd_antisymm h₁ (hcop.dvd_of_dvd_mul_right ⟨k,h₂⟩)
  · rw [←he]
    exact arbitrary_rate H hq hcop hA hr

#print axioms shape
#print axioms rational_grid
end RectangularH3.Wide29.AnyDensity
