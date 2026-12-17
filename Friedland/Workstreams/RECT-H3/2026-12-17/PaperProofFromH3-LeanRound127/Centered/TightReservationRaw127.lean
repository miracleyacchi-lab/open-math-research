import TightReservationData127
import Lean
namespace CenteredTightReservedRaw
def M (i : Nat) := (i+1)*407/25-i*407/25
def next (i : Nat) := (i+1)%25
def tail (i : Nat) : Nat := (#[7,7,6,8,7,7,6,8,7,6,8,7,7,7,8,7,7,8,7,7,7,8,7,7,8] : Array Nat)[i]!
def mask (i : Nat) : Nat := (#[28792,30846,47352,125176,53360,30844,12536,61680,60542,28924,129208,28784,27772,47352,119032,48254,62716,129272,53368,48252,63736,127096,31358,56572,121084] : Array Nat)[i]!
def core (i : Nat) := M i - tail i
def diff (i : Nat) := M i + M (next i) - 25
def idx (g j : Nat) := (g+24-(j+1))%25
def width (g : Nat) := 25 - M g
def slots (g : Nat) := 89 - (M g + M ((g+24)%25))
def pick (i v k : Nat) :=
  if v < core i then (if k < v then k else k+1)
  else (if k < v-core i then core i+k else k-(v-core i))
def paint (i j : Nat) :=
  if (mask i).testBit j then next (next (next i)) else next (next i)
def tint (i v k : Nat) :=
  if v < core i then paint i (min v (pick i v k))
  else if pick i v k < core i then paint i v else paint i (pick i v k)
def weight (g j v : Nat) : Nat :=
  let i := idx g j
  if j < 2 then 1 + ((List.range (diff i)).filter (fun k => tint i v k == g)).length
  else 1
def seat (g j v : Nat) : Nat :=
  ((if j = 0 then (data g).1 else (data g).2) >>> (7*v)) &&& 127
def addr (g j v : Nat) : Option Nat :=
  if j < 2 then some (seat g j v - 1) else none
def localEffects (g j : Nat) : List (Option Nat × Nat) :=
  (List.range (M (idx g j))).map (fun v => (addr g j v,weight g j v))
def effects (g : Nat) : List (Option Nat × Nat) :=
  (List.range 23).flatMap (localEffects g)
def packetSeats (g j : Nat) : List Nat :=
  (List.range (M (idx g j))).map (seat g j)
def packetValid (g j : Nat) : Bool :=
  decide (packetSeats g j).Nodup &&
  (packetSeats g j).all (fun z => decide (0 < z ∧ z ≤ slots g))
def exterior (g : Nat) :=
  ((List.range 23).map (fun j => M (idx g j))).sum
def delivered (g : Nat) :=
  ((effects g).map (fun p => p.2-1)).sum
def demandValid (g : Nat) :=
  decide (slots g * width g - exterior g ≤ delivered g)
def tally (e : Nat) : List (Option Nat × Nat) → Array Nat
  | [] => Array.replicate e 0
  | (none,_)::ys => tally e ys
  | (some z,w)::ys => (tally e ys).modify z (fun n => w+n)
def capValid (g : Nat) : Bool :=
  (tally (slots g) (effects g)).all
    (fun n => decide (n ≤ width g))
def valid (g : Nat) := packetValid g 0 && packetValid g 1 &&
  capValid g && demandValid g

end CenteredTightReservedRaw
