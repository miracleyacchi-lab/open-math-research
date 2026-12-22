import X2OriginalMarkedLedger0534
import X2H0Card0134
import X2ActualNormalizedReceiver0203
namespace RectangularH3.X2
open RectangularH3.EarlyTransport46

/-- The native bookkeeping remainder is positive even for a starless
owner: in that case r=d, not 0. The raw remainder and the native
remainder are distinct. Under d≥2, the empty WP branch is precisely
the starless branch. -/
theorem x2_native_remainder_branches0711 (d y : ℕ) (hd : 2≤d) :
    let rem := y%d
    let eps := if rem=0 then 0 else 1
    let r := if rem=0 then d else rem
    (0<r ∧ r≤d) ∧ (d-r=0 ↔ rem=0) ∧ (eps=0 ↔ rem=0) ∧
    (0<d-r ↔ 0<rem) := by
  intro rem eps r
  have hr : rem<d := Nat.mod_lt _ (by omega)
  by_cases h : rem=0
  · simp [r,eps,h, show 0<d by omega]
  · have hpos : 0<rem := Nat.pos_of_ne_zero h
    have hlt : rem < d := hr
    simp [r,eps,h,show d-rem≠0 by omega]
    omega

/-- The original (75) uses P=pc+eps, NOT P+q_i.
If K equals n_i=d+1 the exact short gate follows. Accordingly true
failure of the short room inequality implies a strict excess quotient
dimension; it is the branch needing the paper's longer rank proof. -/
theorem x2_short_or_excess_of_paper75711
    (d K pc eps qj ej ell : ℕ)
    (hK : d<K) (hp : 0<pc+eps)
    (h75 : (pc+eps)*(d+1)≤K*(ell-(qj+ej))) :
    qj+ej≤ell ∧
    (K=d+1 → pc+eps+qj+ej≤ell) ∧
    (ell<pc+eps+qj+ej → d+1<K) := by
  have hRoom : qj+ej≤ell := by
    by_contra hn
    have hzero : ell-(qj+ej)=0 := by omega
    rw [hzero,Nat.mul_zero] at h75
    have hpos := Nat.mul_pos hp (show 0<d+1 by omega)
    exact (Nat.not_le_of_gt hpos) h75
  have hs : K=d+1 → pc+eps+qj+ej≤ell := by
    intro hEq
    rw [hEq] at h75
    have hm : (d+1)*(pc+eps)≤(d+1)*(ell-(qj+ej)) := by
      simpa only [Nat.mul_comm] using h75
    have hLe := Nat.le_of_mul_le_mul_left hm (Nat.succ_pos d)
    omega
  refine ⟨hRoom,hs,?_⟩
  intro hLong
  by_contra hn
  have he : K=d+1 := by omega
  have := hs he
  omega

#print axioms x2_native_remainder_branches0711
#print axioms x2_short_or_excess_of_paper75711
end RectangularH3.X2

namespace RectangularH3.X2
variable {G : Type*} {B Q T : G→Type*}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]

/-- Exact (78) core roster length including starless primary. The
paper subtracts the RAW remainder y_i % d_i; the native frame uses
r_i=d_i when there is no mark so WP is empty. These remainders
are NOT interchangeable for the starless primary branch. -/
theorem x2_actual_core_all_markers0711 (i j : G) (d y : G→ℕ)
    (hd : ∀u,0<d u) :
    let q:=fun u=>y u/d u
    let rem:=fun u=>y u%d u
    let eps:=fun u=>if rem u=0 then 0 else 1
    let r:=fun u=>if rem u=0 then d u else rem u
    let W:=fun u=>Fin (d u-r u)⊕Fin (r u)
    let WP:=fun u=>Fin (d u-r u)
    let WC:=fun u=>Fin (r u)
    (∀u,Fintype.card (Q u)=q u) →
    (∀u,Fintype.card (T u)=eps u) →
    Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j)=
      ((Fintype.card (B i)+eps i)*(d i+1)-rem i)+
        (q j*(d j+1)+eps j*(rem j+1)) := by
  intro q rem eps r W WP WC hQ hT
  have hr (u : G) : rem u<d u := Nat.mod_lt _ (hd u)
  have hR (u : G) : r u≤d u := by
    by_cases h : rem u=0
    · simp [r,h]
    · change (if rem u=0 then d u else rem u)≤d u
      rw [if_neg h]
      exact (hr u).le
  have hW (u : G) : Fintype.card (W u)=d u := by
    simp only [W,Fintype.card_sum,Fintype.card_fin]
    exact Nat.sub_add_cancel (hR u)
  have hP : Fintype.card (PrimaryMark0134 (B i) (T i) (W i) (WP i))=
      (Fintype.card (B i)+eps i)*(d i+1)-rem i := by
    rw [primary_card0134,hT,hW]
    have h := hr i
    by_cases hm : rem i=0
    · simp [eps,WP,r,hm,Nat.mul_succ,Nat.add_comm]
    · simp only [eps,WP,r,if_neg hm,Fintype.card_fin,one_mul]
      rw [Nat.mul_succ,Nat.add_mul,one_mul]
      omega
  have hSec : Fintype.card (SecondaryMark0134 (Q j) (T j) (W j) (WC j))=
      q j*(d j+1)+eps j*(rem j+1) := by
    rw [secondary_card0134,hQ,hT,hW]
    by_cases hm : rem j=0
    · simp [eps,r,hm,WC]
    · simp [eps,r,hm,WC]
  change Fintype.card (PrimaryMark0134 (B i) (T i) (W i) (WP i) ⊕ SecondaryMark0134 (Q j) (T j) (W j) (WC j)) = _
  rw [Fintype.card_sum,hP,hSec]

#print axioms x2_actual_core_all_markers0711
end RectangularH3.X2
