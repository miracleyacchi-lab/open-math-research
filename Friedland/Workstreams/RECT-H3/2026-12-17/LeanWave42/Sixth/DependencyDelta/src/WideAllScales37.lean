import WideTotalScale37

/-! Arbitrary additive mixtures of exact marked cores of the same
rational density feed the actual critical span with no reduced-axis
upper bound, including when the excess is also arbitrarily large. -/
namespace RectangularH3.Wide29
open Split26 Packet.Multi.Spare
variable {a b c q p t u n W R : ℕ}

inductive Charted (a b q p : ℕ) : ℕ → Prop where
  | zero : Charted a b q p 0
  | seed {t W : ℕ} (hw : W≤b) (g : Scaled a q p t W) : Charted a b q p t
  | add {t u : ℕ} (h : Charted a b q p t) (h' : Charted a b q p u) : Charted a b q p (t+u)

theorem Charted.mul (G : Charted a b q p t) (k : ℕ) : Charted a b q p (t*k) := by
  induction k with
  | zero => rw [Nat.mul_zero];exact .zero
  | succ k ih => rw [Nat.mul_succ];exact ih.add G

theorem Charted.block (G : Charted a b q p n) (ha : 3≤a) (hq : 0<q)
    (hp : q≤p) (hD : q≤q*a-p) (hc : (q*a-p)*b≤p*(a-2)+q*R) (hR : p*n≤R) :
    Block a b q p R n := by
  induction G with
  | zero => exact block_zero ..
  | seed hw g => exact (g.fill ha hq hp hD hw hc).2
  | add f g ih jh =>
    apply block_add _ _ hR
    · rw [Nat.mul_add] at hR;exact ih (by omega)
    · rw [Nat.mul_add] at hR;exact jh (by omega)

theorem Charted.grid (G : Charted a b q p n) (H : Strict a b c)
    (hq : 0<q) (hn : c=q*n) (hr : q*expected a b c=p*c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨hl,hu⟩ := first_ratio_bounds H
  have hp : q<p := by
    have := Nat.mul_lt_mul_of_pos_left hl hq
    rw [hr] at this
    exact Nat.lt_of_mul_lt_mul_right this
  have hD : 2*p<q*a := by
    have := Nat.mul_lt_mul_of_pos_left hu hq
    rw [Nat.mul_left_comm q 2,hr,←Nat.mul_assoc,←Nat.mul_assoc] at this
    exact Nat.lt_of_mul_lt_mul_right this
  have h : expected a b c=p*n :=
    Nat.eq_of_mul_eq_mul_left hq (by rw [hr,Nat.mul_left_comm q p,←hn])
  have ha := H.first
  have hc : (q*a-p)*b≤p*(a-2)+q*expected a b c := by
    have h₀ : q*(a*b)≤(a+b+c-2)*p := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.zero_lt_of_lt H.ordered₂)
      calc
        _ = q*(a*b*c) := by ring
        _ ≤ q*((a+b+c-2)*expected a b c) :=
          Nat.mul_le_mul_left _ (ceiling_bounds H).2.2.1
        _ = _ := by rw [Nat.mul_left_comm,hr];ring
    rw [show a+b+c-2=a-2+b+c by omega,Nat.add_mul,Nat.add_mul,
      Nat.mul_comm (a-2) p,Nat.mul_comm b p,Nat.mul_comm c p,←Nat.mul_assoc q a b] at h₀
    rw [Nat.sub_mul,hr];omega
  have F := G.block (by omega) hq hp.le (by omega) hc h.symm.le
  unfold Block at F
  rw [h,Nat.sub_self,←hn] at F
  rw [h];exact grid_of_realized (realized_bc F)

theorem Scaled.grid (G : Scaled a q p 1 W) (H : Strict a b c)
    (hq : 0<q) (hw : W≤b) (hd : q∣c) (hr : q*expected a b c=p*c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨n,hn⟩ := hd
  have F := (Charted.seed hw G).mul n
  rw [Nat.one_mul] at F
  exact F.grid H hq hn hr

#print axioms Charted.mul
#print axioms Charted.block
#print axioms Charted.grid
#print axioms Scaled.grid
end RectangularH3.Wide29
