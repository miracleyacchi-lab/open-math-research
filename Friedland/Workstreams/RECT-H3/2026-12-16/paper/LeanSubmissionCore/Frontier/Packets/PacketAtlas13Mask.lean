import PacketAtlas13

namespace RectangularH3.Packet.Thirteen

def mask : Nat → Nat
  | 13 => 9499
  | 14 => 10196
  | 15 => 63634
  | 16 => 6301
  | 17 => 197717
  | 18 => 319554
  | 19 => 963073
  | 20 => 1153546
  | 21 => 3951140
  | 22 => 2377862
  | 23 => 15739025
  | 24 => 25894920
  | 25 => 4461074
  | 26 => 102859269
  | 27 => 227541024
  | 28 => 167772165
  | 29 => 570951680
  | 30 => 2032140417
  | 31 => 3221225479
  | 32 => 4831846403
  | 33 => 16241656843
  | 34 => 26982219783
  | 35 => 47781511199
  | 36 => 120259346511
  | 37 => 154619084831
  | 38 => 68719476991
  | 39 => 1000869986359
  | 40 => 1254138839102
  | 41 => 1649267441783
  | 42 => 6871947673790
  | 43 => 12094627905783
  | 44 => 13198704017854
  | 45 => 57724360466935
  | 46 => 90159953478654
  | 47 => 80264348829695
  | 48 => 461837833340926
  | 49 => 721831531122687
  | 50 => 1691048883527678
  | 51 => 3799912187699199
  | 52 => 5629843131611134
  | 53 => 15780208061726463
  | 54 => 34902914292021214
  | 55 => 47569271064149759
  | 56 => 136278418948945887
  | 57 => 283867514014908159
  | 58 => 306244774661324767
  | 59 => 1080864048008134655
  | 60 => 2270100085218475999
  | 61 => 2310346608841588735
  | 62 => 8088464930761605087
  | 63 => 17870987009386872831
  | 64 => 18455752372477951967
  | _ => 0

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n + total f n

def census (p : Nat → Nat → Bool) : Nat :=
  total (fun i => let b := 13+i; total (fun j => if p b j then 1 else 0) (b+1)) 52

def divisible (b j : Nat) : Bool := Atlas.rank 13 b (b+16+j) % 13 == 0
def skipped (b j : Nat) : Bool := (mask b).testBit j

set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

theorem total_keys : census (fun _ _ => true) = 2054 := by decide +kernel
theorem total_uniform : census divisible = 173 := by decide +kernel
theorem total_shifted : census (fun b j => !skipped b j && !divisible b j) = 1244 := by
  decide +kernel
theorem total_omitted : census skipped = 637 := by decide +kernel

#print axioms total_keys
#print axioms total_uniform
#print axioms total_shifted
#print axioms total_omitted

end RectangularH3.Packet.Thirteen
