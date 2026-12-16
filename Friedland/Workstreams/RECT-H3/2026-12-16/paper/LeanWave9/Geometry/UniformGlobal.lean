import UniformShape
import UniformChoice
import PacketMultiBalanced
import PacketDivisible

/-! All divisible long/diagonal formats, without the earlier upper strip
bound. Transposition requires no reordering hypothesis on the stars. -/
namespace RectangularH3.Packet.Multi

theorem uniform_unordered {a b c m : ℕ} (ha : 4≤a) (hb : 4≤b) (hbc : b<c)
    (hl : L a b≤c) (hupper : L a b+c<a*b)
    (hr : expected a b c=a*m)
    (hp : 0<expected a b c ∧ expected a b c<a*b) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨hsize,_⟩ := shape_budget ha hb hbc hl hupper hr hp
  obtain ⟨k,d,e,n,hb',hc',hdA,hd,hk,he,hn,hfull,hs⟩ := choose hsize
  exact balanced_expected hdA hr hb' hc' hsize.1 hk he hn hd hfull hs

theorem long_of_either_divides {a b c : ℕ} (h : Strict a b c)
    (hl : L a b≤c) (hD : a∣expected a b c ∨ b∣expected a b c) :
    GridSpan a b c (expected a b c) := by
  have ha := h.first
  have hab := h.ordered₁
  have hc := h.ordered₂
  have hp := expected_pos_lt_product h
  have hup := upper_room h
  rcases hD with ⟨m,hr⟩ | ⟨m,hr⟩
  · exact uniform_unordered ha (ha.trans hab) hc hl hup hr hp
  · have hL : L b a = L a b := by unfold L; rw [Nat.add_comm b a]
    have hR : expected b a c = expected a b c := by unfold expected; rw [Nat.add_comm b a,Nat.mul_comm b a]
    apply swap_grid
    rw [← hR]
    apply uniform_unordered (ha.trans hab) ha (hab.trans_lt hc)
    · rwa [hL]
    · rwa [hL,Nat.mul_comm b a]
    · rwa [hR]
    · rwa [hR,Nat.mul_comm b a]

#print axioms uniform_unordered
#print axioms long_of_either_divides
end RectangularH3.Packet.Multi
