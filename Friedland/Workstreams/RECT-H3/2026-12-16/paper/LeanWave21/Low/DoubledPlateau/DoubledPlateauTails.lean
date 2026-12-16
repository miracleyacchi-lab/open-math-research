import StableMatchingTails
import PencilWideBudget

/-! Stable short tails, using a matching when the doubled owner count
is even, or a simultaneous two-plane pencil when the slice dimension is
even. Both branches use genuine tangent spaces at the seed dimension. -/
namespace RectangularH3.SubmissionWave21.DoubledPlateau
open ShortPlateau Boundary.Matching SubmissionWave20.StableMatching
open scoped Nat

theorem doubled_budget_tail {a e u t d b : ℕ}
    (ha : 4≤a) (he : a≤e) (hu : 0<u) (hg : u+2<a)
    (hA : a=t+d) (ht : 3≤t)
    (hB : 2*d*e≤t*J a u) (hC : t*J a u+d*D a u≤2*d*e+4)
    (hpar : t%2=0 ∨ (e+u)%2=0) (hb : e≤b) (hp : b%2=e%2) :
    GridSpan a b (b+u) (expected a b (b+u)) := by
  let c := e+u
  let r := t*c/2
  have hr : 2*r=t*c := by
    have hm : (t*c)%2=0 := by
      rw [Nat.mul_mod]
      rcases hpar with hx|hx
      · simp [hx]
      · change c%2=0 at hx
        simp [hx]
    dsimp [r]
    omega
  have hN : a+e+c-2=2*e+J a u := by unfold c J; omega
  have hJ : J a u=D a u+2*u := by unfold J D; omega
  have hE : 2*(a*e)≤(a+e+c-2)*t := by
    rw [hN]
    calc
      2*(a*e)=2*t*e+2*d*e := by rw [hA]; ring
      _ ≤ 2*t*e+t*J a u := Nat.add_le_add_left hB _
      _ = (2*e+J a u)*t := by ring
  have hU : expected a e c≤r := by
    apply (ceilDiv_le_iff_le_mul (by unfold c; omega : 0<a+e+c-2)).mpr
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
    calc
      2*(a*e*c)=(2*(a*e))*c := by ring
      _ ≤ ((a+e+c-2)*t)*c := Nat.mul_le_mul_right _ hE
      _ = 2*((a+e+c-2)*r) := by rw [show 2*((a+e+c-2)*r)=(a+e+c-2)*(2*r) by ring,hr]; ring
  have hI : 4*r+a*D a u+2*d*e=2*a*e+t*J a u+d*D a u := by
    calc
      4*r+a*D a u+2*d*e = 2*(2*r)+a*D a u+2*d*e := by ring
      _ = 2*a*e+t*J a u+d*D a u := by rw [hr,hJ,hA]; unfold c; ring
  have hS : slope a e u r≤4 := by
    have h := congrArg (fun n : ℕ => (n:ℤ)) hI
    have hh : (t:ℤ)*J a u+d*D a u≤2*d*e+4 := by exact_mod_cast hC
    push_cast at h
    unfold slope
    omega
  have hPos : 0<slope a e u (expected a e c) :=
    pos_of_mul_pos_right ((weight_pos hg).trans_le ((expected_le_iff a e u _ hg).mp le_rfl))
      (width_pos hg).le
  have hR : expected a e c=r := by
    unfold slope at hS hPos
    omega
  have hBudget : 2*(a*e)≤2*r+t*L a e := by
    have hn : a+e+c-2=L a e+c := by unfold L; omega
    calc
      2*(a*e) ≤ (a+e+c-2)*t := hE
      _ = 2*r+t*L a e := by rw [hn,hr]; ring
  apply stable_seed (e:=e) ha he hu hg (by rw [hR]; exact hS) _ hb hp
  change GridSpan a e c (expected a e c)
  rw [hR]
  rcases hpar with hx|hx
  · have hHalf : t=2*(t/2) := by omega
    have htL : t*L a e=2*((t/2)*L a e) := by
      rw [show (2*((t/2)*L a e))=(2*(t/2))*L a e by ring,←hHalf]
    have htC : c*t=2*(c*(t/2)) := by
      rw [show 2*(c*(t/2))=c*(2*(t/2)) by ring,←hHalf]
    apply grid_of_matching_budget (t:=t/2) (by omega) (by omega)
      (by unfold c; omega) (by omega)
    · rw [Nat.mul_comm] at htC
      omega
    · omega
  · change c%2=0 at hx
    have hc : c=2*(c/2) := by omega
    have hMark : (c/2)*t≤r := by
      have hEq : t*c=2*((c/2)*t) := by rw [show 2*((c/2)*t)=(2*(c/2))*t by ring,←hc]; ring
      omega
    have h := ShortPencil.Wide.grid_budget (a:=a) (b:=e) (n:=c/2) (t:=t)
      (by unfold c; omega) ht (by omega) he hMark hBudget
    rw [←hc] at h
    exact h

/-- Every first axis a≥7, the short gap four below the diagonal, and
all even widths from (a−1)(a−4) onward. The seed uses exactly one
matching/pencil budget and no unavailable smaller width. -/
theorem fourth_below_diagonal {a b : ℕ} (ha : 7≤a)
    (hb : (a-1)*(a-4)≤b) (hp : b%2=0) :
    GridSpan a b (b+(a-6)) (expected a b (b+(a-6))) := by
  let t := a-1
  let e := (a-1)*(a-4)
  let u := a-6
  have ht : 3≤t := by dsimp [t]; omega
  have he : a≤e := by
    have h := Nat.mul_le_mul_left (a-1) (show 2≤a-4 by omega)
    unfold e
    omega
  have hA : a=t+1 := by dsimp [t]; omega
  have hU : 0<u := by dsimp [u]; omega
  have hG : u+2<a := by dsimp [u]; omega
  have hJ : J a u=2*(a-4) := by unfold J u; omega
  have hD : D a u=4 := by unfold D u; omega
  have hB : 2*1*e=t*J a u := by rw [hJ]; unfold e t; ring
  have hemod : e%2=0 := by
    unfold e
    rw [Nat.mul_mod]
    have h : (a-1)%2=0 ∨ (a-4)%2=0 := by omega
    rcases h with h|h <;> simp [h]
  have hPar : t%2=0 ∨ (e+u)%2=0 := by
    by_cases h : a%2=0
    · right
      have h' : u%2=0 := by unfold u; omega
      omega
    · left
      unfold t
      omega
  exact doubled_budget_tail (by omega) he hU hG hA ht hB.le
    (by rw [hD,←hB]) hPar hb (hp.trans hemod.symm)

#print axioms doubled_budget_tail
#print axioms fourth_below_diagonal
end RectangularH3.SubmissionWave21.DoubledPlateau
