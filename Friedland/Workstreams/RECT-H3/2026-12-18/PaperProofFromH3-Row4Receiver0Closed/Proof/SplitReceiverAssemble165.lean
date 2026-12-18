import SplitReceiverData165
import SplitUnitPhysicalProjection165

namespace RectangularH3.SmallWide.Split165
open Matrix MvPolynomial Submodule RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split162.Pilot RectangularH3.SmallWide.Split164
noncomputable section

def recvF (W : Receiver0Data) : Matrix (Fin 66) (Fin 27) ℂ :=
  (polyHead (b:=66) W.B (markRows (lab roster 0))).map (eval W.p)

theorem recvF_exact (W : Receiver0Data) : recvF W=Hc (frames W.A W.B) W.p 0 := by
  unfold recvF Hc Hp
  have h := congrArg (fun E : Fin 39 ⊕ Fin 27 ≃ Fin 66 =>
    (polyHead (b:=66) E (markRows (lab roster 0))).map (eval W.p)) (frames0 W.A W.B)
  exact h.symm

structure SeatCertificate (W : Receiver0Data) (s : Seat39) where
  mid : Fin 27 → Coords 66
  third : Fin 27 → Coords 118
  origin : ∀ j, box (axis 0) (mid j) (third j) ∈ sameRaw roster next address (midRaw W.p) W.z
  proj : ∀ j, pair (vecMul (mid j) (recvF W)) (vecMul (third j) W.G) =
    pair (((receiver39 W.A W.B W.E W.D s).map (eval W.p)).col j) (axis (seatLabel39 s))

def fillUnit (W : Receiver0Data) (s : Fin 30) : SeatCertificate W (.inr (.inr s)) where
  mid := fun j => midRaw W.p (unitMarks s j)
  third := fun j => W.z (unitThirdMark s j)
  origin := fun j => (unit_projected_origin W.A W.B W.p W.z W.G W.heads W.pivots W.thirdAt s j).1
  proj := fun j => (unit_projected_origin W.A W.B W.p W.z W.G W.heads W.pivots W.thirdAt s j).2

private abbrev ready0 (W : Receiver0Data) :=
  @ReceiverReady 15 66 118 593 m roster next address (midRaw W.p) W.z 0

theorem recvMiddle (W : Receiver0Data) :
    QuotientSplit (labels (midRaw W.p) (lab roster 0)) (recvF W) := by
  rw [recvF_exact]
  exact W.heads 0

theorem recvIncoming (W : Receiver0Data) :
    Function.Surjective (fun X : Fin (m (next.symm 0)) → ℂ =>
      vecMul X (labels (midRaw W.p) (lab roster (next.symm 0)) * recvF W)) := by
  rw [recvF_exact]
  exact receiver0_incoming W

def fillAll (W : Receiver0Data)
    (L : ∀ h : Fin 6, SeatCertificate W (.inl h))
    (R : ∀ t : Fin 3, SeatCertificate W (.inr (.inl t)))
    (s : Seat39) : SeatCertificate W s := match s with
  | .inl h => L h
  | .inr (.inl t) => R t
  | .inr (.inr i) => fillUnit W i

theorem span_of_certificates (W : Receiver0Data) (B : ∀ s, SeatCertificate W s) :
    span ℂ (Set.range (fun j : Seat39 × Fin 27 =>
      pair (vecMul ((B j.1).mid j.2) (recvF W)) (vecMul ((B j.1).third j.2) W.G)))=⊤ := by
  have hh : (fun j : Seat39 × Fin 27 =>
      pair (vecMul ((B j.1).mid j.2) (recvF W)) (vecMul ((B j.1).third j.2) W.G)) =
    (fun j : Seat39 × Fin 27 =>
      pair (((receiver39 W.A W.B W.E W.D j.1).map (eval W.p)).col j.2) (axis (seatLabel39 j.1))) :=
    funext fun j => (B j.1).proj j.2
  rw [hh]
  exact projected_receiver39 (fun s : Seat39 => (receiver39 W.A W.B W.E W.D s).map (eval W.p)) (fun s => W.rank s)

def receiver_ready_of_certificates (W : Receiver0Data) (B : ∀ s, SeatCertificate W s) :
    ready0 W where
  F := recvF W
  G := W.G
  middle := recvMiddle W
  third := W.third
  incoming := recvIncoming W
  T := Seat39 × Fin 27
  Y := fun j => (B j.1).mid j.2
  Z := fun j => (B j.1).third j.2
  origins := fun j => (B j.1).origin j.2
  projected := span_of_certificates W B

theorem assemble_receiver0 (W : Receiver0Data)
    (L : ∀ h : Fin 6, SeatCertificate W (.inl h))
    (R : ∀ t : Fin 3, SeatCertificate W (.inr (.inl t))) :
    Nonempty (ready0 W) :=
  ⟨receiver_ready_of_certificates W (fillAll W L R)⟩

#print axioms assemble_receiver0
end
end RectangularH3.SmallWide.Split165
