import WideInvoices37
import WideTotalScale37
import WidePencilLift35

/-! A local nominal owner density p/q is distinct from the density P/Q
of the entire piece. Only k*q slots are marked. The other Q−k*q slots
use one simultaneous pure-arm chart from the true complementary owners.
No integrality of P/Q is imposed. -/
namespace RectangularH3.Middle38.SplitPrice
open Split26 Wide29 Wide29.Tickets
variable {a q p Q P T w k u : ℕ}

theorem seeded (ha : 3≤a) (hq : 0<q) (hp : q≤p) (hd : q+p≤q*a)
    (hw : u≤w) (seed : Scaled a q p 1 u)
    (he : q*a*w+2*p≤p*(a+w)+q*T) : Wide29.Piece a q w T p := by
  have hz : p*(a-2)+2*p=p*a := by
    rw [Nat.mul_comm 2 p,←Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have hc : (q*a-p)*w≤p*(a-2)+q*T := by
    rw [Nat.sub_mul]
    rw [Nat.mul_add p a w] at he
    omega
  have H := (seed.fill ha hq hp (by omega) hw hc).2
  simpa only [Wide29.Piece,Nat.mul_one] using H

theorem half_right (hp : 3≤p) (ho : p%2≠0) (ha : p<a) (hw : a≤w)
    (he : 2*a*w+2*p≤p*(a+w)+2*T) : Wide29.Piece a 2 w T p := by
  obtain ⟨u,y,hu,h,g⟩ := pencil_anchor hp ho ha
  exact seeded (by omega) (by decide) (by omega) (by omega)
    (hu.trans hw) ⟨y,by simpa only [Nat.mul_one] using h,by simpa only [Nat.mul_one] using g⟩ he

theorem half (hp : 3≤p) (ho : p%2≠0) (ha : p<a) (hw : p<w)
    (he : 2*a*w+2*p≤p*(a+w)+2*T) : Wide29.Piece a 2 w T p := by
  rcases le_total a w with z|z
  · exact half_right hp ho ha z he
  rw [Nat.mul_right_comm 2 a w,Nat.add_comm a w] at he
  have g := half_right hp ho hw z he
  exact realized_ab (realized_bc (realized_ab g))

theorem stagger (ha : 3≤a) (base : Wide29.Piece a q w T p)
    (hk : k*q≤Q) (ht : k*p≤T)
    (hy : Q-k*q≤P-k*p) (hw : w≤T)
    (hc : a*(Q-k*q)*w≤(Q-k*q)*T+w*(P-k*p)) :
    Band a Q P w T (k*p) (k*p) := by
  have G : NatRealized a (Q-k*q) w 0 0 T (P-k*p) := by
    by_cases h : Q-k*q=0
    · rw [h];exact realized_bc (emptyC ..)
    exact Poles.total_arm ha (by omega) hy hw hc
  have F := repeat_piece base k ht
  have H := realized_nat_split a w (k*q) (Q-k*q) (k*p) 0 0 0 0 (P-k*p) (T-k*p)
    (by rw [Nat.add_zero];exact realized_bc F)
    (by rw [Nat.sub_add_cancel ht];exact realized_bc G)
  simp only [Nat.add_sub_of_le hk,Nat.add_zero,Nat.zero_add] at H
  refine ⟨le_rfl,ht,?_⟩
  intro r hr hu _
  rw [show r=k*p by omega]
  exact realized_bc H

#print axioms seeded
#print axioms half_right
#print axioms half
#print axioms stagger
end RectangularH3.Middle38.SplitPrice
