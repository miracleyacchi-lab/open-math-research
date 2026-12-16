import EchoForestMatch39
import EchoForestDetection39
import EchoForestNotch39
import EchoForestSelect39
import EchoForestTicket39
import EchoForestEntrance39

/-! From kernel-level pure-natural certificate checks to all widths of
one parity. All matrix, complex, orbit and projection hypotheses are
discharged here, not supplied by the specialization. -/
namespace RectangularH3.Wide29.Forest39.Raster
noncomputable section
variable {j t k q n p den s : ℕ} [NeZero q] [NeZero t] [NeZero k] [NeZero j] [NeZero n]
    [Fact p.Prime] {B : Sheet j t k q n} {A V : ℕ → ℕ → ℕ} {T L : Plan} {D : Notches}

theorem Ticket.redeem (H : Ticket p den B D T L A V)
    (rows : 2*j+t=s+2) (cols : k+s=q) (size : n=2*j*s+2) :
    Progression s j q := by
  have M : Stamp B.frame B.address 0 0 (lhs A) (rhs (p:=p) V) (aux n) :=
    ⟨read_inverse H.square,Sheet.entries H.basic H.tolls H.rows,Sheet.observed H.basic H.answers⟩
  apply M.series (Sheet.cut_seed H.anchors H.flats H.contacts)
    (Sheet.addr_inj H.basic) (Sheet.c_inj H.basic) (Sheet.low_zero H.basic)
    (Sheet.edge_zero H.basic) B.v_ne B.w_ne
  · simpa only [Fintype.card_fin] using rows
  · simpa only [Fintype.card_fin] using cols
  · exact Fintype.card_fin _
  · simpa only [Fintype.card_fin] using size
  exact Sheet.covers H.basic H.cover

#print axioms Ticket.redeem
end
end RectangularH3.Wide29.Forest39.Raster
