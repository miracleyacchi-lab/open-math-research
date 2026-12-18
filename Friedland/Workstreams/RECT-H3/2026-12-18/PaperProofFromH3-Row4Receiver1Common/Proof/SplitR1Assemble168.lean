import SplitR1UnitProjected168
import SplitCommon154

namespace RectangularH3.SmallWide.Split168
open Matrix MvPolynomial Submodule RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.EarlyTransport46 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split167
noncomputable section

def recvF1 (W : R1Data) : Matrix (Fin 66) (Fin 26) ℂ :=
  (polyHead (b:=66) (s:=40) W.R (markRows own1)).map (eval W.x)
theorem recvF1_exact (W : R1Data) : recvF1 W=Hc (frames1 W.R W.S W.S') W.x 1 := by
  unfold recvF1 Hc Hp
  exact (congrArg (fun E : Fin 40 ⊕ Fin 26 ≃ Fin 66 =>
    (polyHead (b:=66) (s:=40) E (markRows own1)).map (eval W.x))
    (frames1_one W.R W.S W.S')).symm

theorem r1_incoming (W : R1Data) :
    Function.Surjective (fun X : Fin 39 → ℂ =>
      vecMul X (labels (midRaw W.x) (lab roster 0) * recvF1 W)) := by
  rw [recvF1_exact]
  let j : Pick 0 := Fin.castLEEmb (by decide)
  exact incoming_of_selected (b:=66) (s:=40) (n:=39) _ j (W.pivots 0 j)

structure R1SeatCertificate (W : R1Data) (s : R1Seat) where
  mid : Fin 26 → Coords 66
  third : Fin 26 → Coords 118
  origin : ∀ j, box (axis 1) (mid j) (third j) ∈ sameRaw roster next address (midRaw W.x) W.z
  proj : ∀ j, pair (vecMul (mid j) (recvF1 W)) (vecMul (third j) W.G) =
    pair (((receiver1Middle W.R W.S W.S' W.E W.E' s).map (eval W.x)).col j) (axis (r1SeatAxis s))

def r1FillUnit (W : R1Data) (s : Fin 28) : R1SeatCertificate W (.inr s) where
  mid := fun j => midRaw W.x (label1 s j)
  third := fun j => W.z (unit1Third s j)
  origin := fun j => (r1_unit_projected_origin W s j).1
  proj := fun j => (r1_unit_projected_origin W s j).2

def r1Certificates (W : R1Data) (h : ∀ t, R1SeatCertificate W (.inl t))
    (s : R1Seat) : R1SeatCertificate W s := match s with
  | .inl t => h t
  | .inr i => r1FillUnit W i

theorem r1Span_of_certs (W : R1Data) (B : ∀ s,R1SeatCertificate W s) :
    span ℂ (Set.range (fun j : R1Seat × Fin 26 =>
      pair (vecMul ((B j.1).mid j.2) (recvF1 W)) (vecMul ((B j.1).third j.2) W.G)))=⊤ := by
  have he : (fun j : R1Seat × Fin 26 =>
      pair (vecMul ((B j.1).mid j.2) (recvF1 W)) (vecMul ((B j.1).third j.2) W.G)) =
    (fun j : R1Seat × Fin 26 =>
      pair (((receiver1Middle W.R W.S W.S' W.E W.E' j.1).map (eval W.x)).col j.2) (axis (r1SeatAxis j.1))) :=
    funext fun j => (B j.1).proj j.2
  rw [he]
  exact r1_projected_span (fun s : R1Seat => (receiver1Middle W.R W.S W.S' W.E W.E' s).map (eval W.x))
    (fun s => W.rank s)

def r1_ready_of_certs (W : R1Data) (B : ∀ s,R1SeatCertificate W s) :
    @ReceiverReady 15 66 118 593 m roster next address (midRaw W.x) W.z 1 where
  F := recvF1 W
  G := W.G
  middle := by rw [recvF1_exact]; exact W.heads 1
  third := W.third
  incoming := r1_incoming W
  T := R1Seat × Fin 26
  Y := fun j => (B j.1).mid j.2
  Z := fun j => (B j.1).third j.2
  origins := fun j => (B j.1).origin j.2
  projected := r1Span_of_certs W B

#print axioms r1_ready_of_certs
end
end RectangularH3.SmallWide.Split168
