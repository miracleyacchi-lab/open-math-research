import SeedThin11_13_15Old0
import SeedThin11_13_15Old6
import SeedThin11_13_15Bound0
import SeedThin11_13_15Bound40
import PackedLabelsGrid
import CachedReduced
import PackedLabelsThin19
import SeedThin11_13_15Slice0
import SeedThin11_13_15Slice10
import SeedThin11_13_15Slice20
import SeedThin11_13_15Slice30
import SeedThin11_13_15Slice40
import SeedThin11_13_15Slice50
import SeedThin11_13_15Slice60
import SeedThin11_13_15Slice70
import SeedThin11_13_15Slice80
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
abbrev Q11_13_15 : Data := Thin19.Q11_13_15
abbrev Q11_13_15_red : Reduced := Thin19.Q11_13_15_red
abbrev Q11_13_15_xt1 : FastBinary.Tree := Thin19.Q11_13_15_xt1
abbrev Q11_13_15_yt1 : FastBinary.Tree := Thin19.Q11_13_15_yt1
theorem Q11_13_15_old : checkOld Q11_13_15 11 13 85 58 = true := by
  apply FastBinary.checkRange_complete
  change ∀ i < 11, Thin19.Q11_13_15_oldAt i = true
  have h0 := check_zero Thin19.Q11_13_15_oldAt
  have h1 := check_step (p:=Thin19.Q11_13_15_oldAt) (n:=0) h0 Thin19.Q11_13_15_oldAt0
  have h2 := check_step (p:=Thin19.Q11_13_15_oldAt) (n:=1) h1 Thin19.Q11_13_15_oldAt1
  have h3 := check_step (p:=Thin19.Q11_13_15_oldAt) (n:=2) h2 Thin19.Q11_13_15_oldAt2
  have h4 := check_step (p:=Thin19.Q11_13_15_oldAt) (n:=3) h3 Thin19.Q11_13_15_oldAt3
  have h5 := check_step (p:=Thin19.Q11_13_15_oldAt) (n:=4) h4 Thin19.Q11_13_15_oldAt4
  have h6 := check_step (p:=Thin19.Q11_13_15_oldAt) (n:=5) h5 Thin19.Q11_13_15_oldAt5
  have h7 := check_step (p:=Thin19.Q11_13_15_oldAt) (n:=6) h6 Thin19.Q11_13_15_oldAt6
  have h8 := check_step (p:=Thin19.Q11_13_15_oldAt) (n:=7) h7 Thin19.Q11_13_15_oldAt7
  have h9 := check_step (p:=Thin19.Q11_13_15_oldAt) (n:=8) h8 Thin19.Q11_13_15_oldAt8
  have h10 := check_step (p:=Thin19.Q11_13_15_oldAt) (n:=9) h9 Thin19.Q11_13_15_oldAt9
  have h11 := check_step (p:=Thin19.Q11_13_15_oldAt) (n:=10) h10 Thin19.Q11_13_15_oldAt10
  exact h11
theorem Q11_13_15_ub : checksBounds Q11_13_15 1275 11 13 58 = true := by
  apply FastBinary.checkRange_complete
  change ∀ i < 58, Thin19.Q11_13_15_boundAt i = true
  have h0 := check_zero Thin19.Q11_13_15_boundAt
  have h1 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=0) h0 Thin19.Q11_13_15_boundAt0
  have h2 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=1) h1 Thin19.Q11_13_15_boundAt1
  have h3 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=2) h2 Thin19.Q11_13_15_boundAt2
  have h4 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=3) h3 Thin19.Q11_13_15_boundAt3
  have h5 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=4) h4 Thin19.Q11_13_15_boundAt4
  have h6 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=5) h5 Thin19.Q11_13_15_boundAt5
  have h7 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=6) h6 Thin19.Q11_13_15_boundAt6
  have h8 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=7) h7 Thin19.Q11_13_15_boundAt7
  have h9 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=8) h8 Thin19.Q11_13_15_boundAt8
  have h10 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=9) h9 Thin19.Q11_13_15_boundAt9
  have h11 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=10) h10 Thin19.Q11_13_15_boundAt10
  have h12 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=11) h11 Thin19.Q11_13_15_boundAt11
  have h13 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=12) h12 Thin19.Q11_13_15_boundAt12
  have h14 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=13) h13 Thin19.Q11_13_15_boundAt13
  have h15 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=14) h14 Thin19.Q11_13_15_boundAt14
  have h16 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=15) h15 Thin19.Q11_13_15_boundAt15
  have h17 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=16) h16 Thin19.Q11_13_15_boundAt16
  have h18 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=17) h17 Thin19.Q11_13_15_boundAt17
  have h19 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=18) h18 Thin19.Q11_13_15_boundAt18
  have h20 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=19) h19 Thin19.Q11_13_15_boundAt19
  have h21 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=20) h20 Thin19.Q11_13_15_boundAt20
  have h22 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=21) h21 Thin19.Q11_13_15_boundAt21
  have h23 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=22) h22 Thin19.Q11_13_15_boundAt22
  have h24 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=23) h23 Thin19.Q11_13_15_boundAt23
  have h25 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=24) h24 Thin19.Q11_13_15_boundAt24
  have h26 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=25) h25 Thin19.Q11_13_15_boundAt25
  have h27 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=26) h26 Thin19.Q11_13_15_boundAt26
  have h28 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=27) h27 Thin19.Q11_13_15_boundAt27
  have h29 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=28) h28 Thin19.Q11_13_15_boundAt28
  have h30 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=29) h29 Thin19.Q11_13_15_boundAt29
  have h31 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=30) h30 Thin19.Q11_13_15_boundAt30
  have h32 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=31) h31 Thin19.Q11_13_15_boundAt31
  have h33 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=32) h32 Thin19.Q11_13_15_boundAt32
  have h34 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=33) h33 Thin19.Q11_13_15_boundAt33
  have h35 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=34) h34 Thin19.Q11_13_15_boundAt34
  have h36 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=35) h35 Thin19.Q11_13_15_boundAt35
  have h37 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=36) h36 Thin19.Q11_13_15_boundAt36
  have h38 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=37) h37 Thin19.Q11_13_15_boundAt37
  have h39 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=38) h38 Thin19.Q11_13_15_boundAt38
  have h40 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=39) h39 Thin19.Q11_13_15_boundAt39
  have h41 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=40) h40 Thin19.Q11_13_15_boundAt40
  have h42 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=41) h41 Thin19.Q11_13_15_boundAt41
  have h43 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=42) h42 Thin19.Q11_13_15_boundAt42
  have h44 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=43) h43 Thin19.Q11_13_15_boundAt43
  have h45 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=44) h44 Thin19.Q11_13_15_boundAt44
  have h46 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=45) h45 Thin19.Q11_13_15_boundAt45
  have h47 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=46) h46 Thin19.Q11_13_15_boundAt46
  have h48 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=47) h47 Thin19.Q11_13_15_boundAt47
  have h49 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=48) h48 Thin19.Q11_13_15_boundAt48
  have h50 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=49) h49 Thin19.Q11_13_15_boundAt49
  have h51 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=50) h50 Thin19.Q11_13_15_boundAt50
  have h52 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=51) h51 Thin19.Q11_13_15_boundAt51
  have h53 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=52) h52 Thin19.Q11_13_15_boundAt52
  have h54 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=53) h53 Thin19.Q11_13_15_boundAt53
  have h55 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=54) h54 Thin19.Q11_13_15_boundAt54
  have h56 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=55) h55 Thin19.Q11_13_15_boundAt55
  have h57 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=56) h56 Thin19.Q11_13_15_boundAt56
  have h58 := check_step (p:=Thin19.Q11_13_15_boundAt) (n:=57) h57 Thin19.Q11_13_15_boundAt57
  exact h58
theorem Q11_13_15_xlab : labelsCheck Q11_13_15.x Q11_13_15_xt1 11 58 = true := by kernel_bool_refl
theorem Q11_13_15_ylab : labelsCheck Q11_13_15.y Q11_13_15_yt1 13 58 = true := by kernel_bool_refl
end RectangularH3.QuotientBinary

namespace RectangularH3.QuotientBinary
namespace Thin19
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

-- The arithmetic shards import only the binary core and one copy of the
-- data; these equalities identify that copy with the wider verifier's data.
private theorem sameD :
    Q11_13_15_red = RectangularH3.QuotientBinary.Q11_13_15_red := rfl
private theorem sameX :
    Q11_13_15_xt1 = RectangularH3.QuotientBinary.Q11_13_15_xt1 := rfl
private theorem sameY :
    Q11_13_15_yt1 = RectangularH3.QuotientBinary.Q11_13_15_yt1 := rfl

private theorem sameRow (D : Reduced) (X Y : FastBinary.Tree) (a b q : Nat) :
    labelsRow D X Y a b q = RectangularH3.QuotientBinary.labelsRow D X Y a b q := rfl

private theorem sameProduct (D : Reduced) (W a b c r q : Nat) :
    labelsProductCheck D W a b c r q =
    RectangularH3.QuotientBinary.labelsProductCheck D W a b c r q := rfl
end Thin19

theorem thin11x13x15Row (q : Nat)
    (h : Thin19.labelsRow Thin19.Q11_13_15_red Thin19.Q11_13_15_xt1
        Thin19.Q11_13_15_yt1 11 13 q = true) :
    labelsRow Q11_13_15_red Q11_13_15_xt1 Q11_13_15_yt1 11 13 q = true := by
  rw [Thin19.sameD, Thin19.sameX, Thin19.sameY, Thin19.sameRow] at h
  exact h

theorem thin11x13x15Product (q : Nat)
    (h : Thin19.labelsProductCheck Thin19.Q11_13_15_red 1275 11 13 15 58 q = true) :
    labelsProductCheck Q11_13_15_red 1275 11 13 15 58 q = true := by
  rw [Thin19.sameD, Thin19.sameProduct] at h
  exact h

#print axioms thin11x13x15Row
#print axioms thin11x13x15Product
end RectangularH3.QuotientBinary

namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem thin11_13_15_rows : ∀ q < 85, labelsRow Q11_13_15_red Q11_13_15_xt1 Q11_13_15_yt1 11 13 q = true := by
  let p : Nat → Bool := labelsRow Q11_13_15_red Q11_13_15_xt1 Q11_13_15_yt1 11 13
  have h0 := check_zero p
  have h1 := check_step (p := p) (n := 0) h0 (thin11x13x15Row 0 Thin19.thin11_13_15_row_0)
  have h2 := check_step (p := p) (n := 1) h1 (thin11x13x15Row 1 Thin19.thin11_13_15_row_1)
  have h3 := check_step (p := p) (n := 2) h2 (thin11x13x15Row 2 Thin19.thin11_13_15_row_2)
  have h4 := check_step (p := p) (n := 3) h3 (thin11x13x15Row 3 Thin19.thin11_13_15_row_3)
  have h5 := check_step (p := p) (n := 4) h4 (thin11x13x15Row 4 Thin19.thin11_13_15_row_4)
  have h6 := check_step (p := p) (n := 5) h5 (thin11x13x15Row 5 Thin19.thin11_13_15_row_5)
  have h7 := check_step (p := p) (n := 6) h6 (thin11x13x15Row 6 Thin19.thin11_13_15_row_6)
  have h8 := check_step (p := p) (n := 7) h7 (thin11x13x15Row 7 Thin19.thin11_13_15_row_7)
  have h9 := check_step (p := p) (n := 8) h8 (thin11x13x15Row 8 Thin19.thin11_13_15_row_8)
  have h10 := check_step (p := p) (n := 9) h9 (thin11x13x15Row 9 Thin19.thin11_13_15_row_9)
  have h11 := check_step (p := p) (n := 10) h10 (thin11x13x15Row 10 Thin19.thin11_13_15_row_10)
  have h12 := check_step (p := p) (n := 11) h11 (thin11x13x15Row 11 Thin19.thin11_13_15_row_11)
  have h13 := check_step (p := p) (n := 12) h12 (thin11x13x15Row 12 Thin19.thin11_13_15_row_12)
  have h14 := check_step (p := p) (n := 13) h13 (thin11x13x15Row 13 Thin19.thin11_13_15_row_13)
  have h15 := check_step (p := p) (n := 14) h14 (thin11x13x15Row 14 Thin19.thin11_13_15_row_14)
  have h16 := check_step (p := p) (n := 15) h15 (thin11x13x15Row 15 Thin19.thin11_13_15_row_15)
  have h17 := check_step (p := p) (n := 16) h16 (thin11x13x15Row 16 Thin19.thin11_13_15_row_16)
  have h18 := check_step (p := p) (n := 17) h17 (thin11x13x15Row 17 Thin19.thin11_13_15_row_17)
  have h19 := check_step (p := p) (n := 18) h18 (thin11x13x15Row 18 Thin19.thin11_13_15_row_18)
  have h20 := check_step (p := p) (n := 19) h19 (thin11x13x15Row 19 Thin19.thin11_13_15_row_19)
  have h21 := check_step (p := p) (n := 20) h20 (thin11x13x15Row 20 Thin19.thin11_13_15_row_20)
  have h22 := check_step (p := p) (n := 21) h21 (thin11x13x15Row 21 Thin19.thin11_13_15_row_21)
  have h23 := check_step (p := p) (n := 22) h22 (thin11x13x15Row 22 Thin19.thin11_13_15_row_22)
  have h24 := check_step (p := p) (n := 23) h23 (thin11x13x15Row 23 Thin19.thin11_13_15_row_23)
  have h25 := check_step (p := p) (n := 24) h24 (thin11x13x15Row 24 Thin19.thin11_13_15_row_24)
  have h26 := check_step (p := p) (n := 25) h25 (thin11x13x15Row 25 Thin19.thin11_13_15_row_25)
  have h27 := check_step (p := p) (n := 26) h26 (thin11x13x15Row 26 Thin19.thin11_13_15_row_26)
  have h28 := check_step (p := p) (n := 27) h27 (thin11x13x15Row 27 Thin19.thin11_13_15_row_27)
  have h29 := check_step (p := p) (n := 28) h28 (thin11x13x15Row 28 Thin19.thin11_13_15_row_28)
  have h30 := check_step (p := p) (n := 29) h29 (thin11x13x15Row 29 Thin19.thin11_13_15_row_29)
  have h31 := check_step (p := p) (n := 30) h30 (thin11x13x15Row 30 Thin19.thin11_13_15_row_30)
  have h32 := check_step (p := p) (n := 31) h31 (thin11x13x15Row 31 Thin19.thin11_13_15_row_31)
  have h33 := check_step (p := p) (n := 32) h32 (thin11x13x15Row 32 Thin19.thin11_13_15_row_32)
  have h34 := check_step (p := p) (n := 33) h33 (thin11x13x15Row 33 Thin19.thin11_13_15_row_33)
  have h35 := check_step (p := p) (n := 34) h34 (thin11x13x15Row 34 Thin19.thin11_13_15_row_34)
  have h36 := check_step (p := p) (n := 35) h35 (thin11x13x15Row 35 Thin19.thin11_13_15_row_35)
  have h37 := check_step (p := p) (n := 36) h36 (thin11x13x15Row 36 Thin19.thin11_13_15_row_36)
  have h38 := check_step (p := p) (n := 37) h37 (thin11x13x15Row 37 Thin19.thin11_13_15_row_37)
  have h39 := check_step (p := p) (n := 38) h38 (thin11x13x15Row 38 Thin19.thin11_13_15_row_38)
  have h40 := check_step (p := p) (n := 39) h39 (thin11x13x15Row 39 Thin19.thin11_13_15_row_39)
  have h41 := check_step (p := p) (n := 40) h40 (thin11x13x15Row 40 Thin19.thin11_13_15_row_40)
  have h42 := check_step (p := p) (n := 41) h41 (thin11x13x15Row 41 Thin19.thin11_13_15_row_41)
  have h43 := check_step (p := p) (n := 42) h42 (thin11x13x15Row 42 Thin19.thin11_13_15_row_42)
  have h44 := check_step (p := p) (n := 43) h43 (thin11x13x15Row 43 Thin19.thin11_13_15_row_43)
  have h45 := check_step (p := p) (n := 44) h44 (thin11x13x15Row 44 Thin19.thin11_13_15_row_44)
  have h46 := check_step (p := p) (n := 45) h45 (thin11x13x15Row 45 Thin19.thin11_13_15_row_45)
  have h47 := check_step (p := p) (n := 46) h46 (thin11x13x15Row 46 Thin19.thin11_13_15_row_46)
  have h48 := check_step (p := p) (n := 47) h47 (thin11x13x15Row 47 Thin19.thin11_13_15_row_47)
  have h49 := check_step (p := p) (n := 48) h48 (thin11x13x15Row 48 Thin19.thin11_13_15_row_48)
  have h50 := check_step (p := p) (n := 49) h49 (thin11x13x15Row 49 Thin19.thin11_13_15_row_49)
  have h51 := check_step (p := p) (n := 50) h50 (thin11x13x15Row 50 Thin19.thin11_13_15_row_50)
  have h52 := check_step (p := p) (n := 51) h51 (thin11x13x15Row 51 Thin19.thin11_13_15_row_51)
  have h53 := check_step (p := p) (n := 52) h52 (thin11x13x15Row 52 Thin19.thin11_13_15_row_52)
  have h54 := check_step (p := p) (n := 53) h53 (thin11x13x15Row 53 Thin19.thin11_13_15_row_53)
  have h55 := check_step (p := p) (n := 54) h54 (thin11x13x15Row 54 Thin19.thin11_13_15_row_54)
  have h56 := check_step (p := p) (n := 55) h55 (thin11x13x15Row 55 Thin19.thin11_13_15_row_55)
  have h57 := check_step (p := p) (n := 56) h56 (thin11x13x15Row 56 Thin19.thin11_13_15_row_56)
  have h58 := check_step (p := p) (n := 57) h57 (thin11x13x15Row 57 Thin19.thin11_13_15_row_57)
  have h59 := check_step (p := p) (n := 58) h58 (thin11x13x15Row 58 Thin19.thin11_13_15_row_58)
  have h60 := check_step (p := p) (n := 59) h59 (thin11x13x15Row 59 Thin19.thin11_13_15_row_59)
  have h61 := check_step (p := p) (n := 60) h60 (thin11x13x15Row 60 Thin19.thin11_13_15_row_60)
  have h62 := check_step (p := p) (n := 61) h61 (thin11x13x15Row 61 Thin19.thin11_13_15_row_61)
  have h63 := check_step (p := p) (n := 62) h62 (thin11x13x15Row 62 Thin19.thin11_13_15_row_62)
  have h64 := check_step (p := p) (n := 63) h63 (thin11x13x15Row 63 Thin19.thin11_13_15_row_63)
  have h65 := check_step (p := p) (n := 64) h64 (thin11x13x15Row 64 Thin19.thin11_13_15_row_64)
  have h66 := check_step (p := p) (n := 65) h65 (thin11x13x15Row 65 Thin19.thin11_13_15_row_65)
  have h67 := check_step (p := p) (n := 66) h66 (thin11x13x15Row 66 Thin19.thin11_13_15_row_66)
  have h68 := check_step (p := p) (n := 67) h67 (thin11x13x15Row 67 Thin19.thin11_13_15_row_67)
  have h69 := check_step (p := p) (n := 68) h68 (thin11x13x15Row 68 Thin19.thin11_13_15_row_68)
  have h70 := check_step (p := p) (n := 69) h69 (thin11x13x15Row 69 Thin19.thin11_13_15_row_69)
  have h71 := check_step (p := p) (n := 70) h70 (thin11x13x15Row 70 Thin19.thin11_13_15_row_70)
  have h72 := check_step (p := p) (n := 71) h71 (thin11x13x15Row 71 Thin19.thin11_13_15_row_71)
  have h73 := check_step (p := p) (n := 72) h72 (thin11x13x15Row 72 Thin19.thin11_13_15_row_72)
  have h74 := check_step (p := p) (n := 73) h73 (thin11x13x15Row 73 Thin19.thin11_13_15_row_73)
  have h75 := check_step (p := p) (n := 74) h74 (thin11x13x15Row 74 Thin19.thin11_13_15_row_74)
  have h76 := check_step (p := p) (n := 75) h75 (thin11x13x15Row 75 Thin19.thin11_13_15_row_75)
  have h77 := check_step (p := p) (n := 76) h76 (thin11x13x15Row 76 Thin19.thin11_13_15_row_76)
  have h78 := check_step (p := p) (n := 77) h77 (thin11x13x15Row 77 Thin19.thin11_13_15_row_77)
  have h79 := check_step (p := p) (n := 78) h78 (thin11x13x15Row 78 Thin19.thin11_13_15_row_78)
  have h80 := check_step (p := p) (n := 79) h79 (thin11x13x15Row 79 Thin19.thin11_13_15_row_79)
  have h81 := check_step (p := p) (n := 80) h80 (thin11x13x15Row 80 Thin19.thin11_13_15_row_80)
  have h82 := check_step (p := p) (n := 81) h81 (thin11x13x15Row 81 Thin19.thin11_13_15_row_81)
  have h83 := check_step (p := p) (n := 82) h82 (thin11x13x15Row 82 Thin19.thin11_13_15_row_82)
  have h84 := check_step (p := p) (n := 83) h83 (thin11x13x15Row 83 Thin19.thin11_13_15_row_83)
  have h85 := check_step (p := p) (n := 84) h84 (thin11x13x15Row 84 Thin19.thin11_13_15_row_84)
  exact h85
theorem thin11_13_15_prods : ∀ q < 85, labelsProductCheck Q11_13_15_red 1275 11 13 15 58 q = true := by
  let p : Nat → Bool := labelsProductCheck Q11_13_15_red 1275 11 13 15 58
  have h0 := check_zero p
  have h1 := check_step (p := p) (n := 0) h0 (thin11x13x15Product 0 Thin19.thin11_13_15_prod_0)
  have h2 := check_step (p := p) (n := 1) h1 (thin11x13x15Product 1 Thin19.thin11_13_15_prod_1)
  have h3 := check_step (p := p) (n := 2) h2 (thin11x13x15Product 2 Thin19.thin11_13_15_prod_2)
  have h4 := check_step (p := p) (n := 3) h3 (thin11x13x15Product 3 Thin19.thin11_13_15_prod_3)
  have h5 := check_step (p := p) (n := 4) h4 (thin11x13x15Product 4 Thin19.thin11_13_15_prod_4)
  have h6 := check_step (p := p) (n := 5) h5 (thin11x13x15Product 5 Thin19.thin11_13_15_prod_5)
  have h7 := check_step (p := p) (n := 6) h6 (thin11x13x15Product 6 Thin19.thin11_13_15_prod_6)
  have h8 := check_step (p := p) (n := 7) h7 (thin11x13x15Product 7 Thin19.thin11_13_15_prod_7)
  have h9 := check_step (p := p) (n := 8) h8 (thin11x13x15Product 8 Thin19.thin11_13_15_prod_8)
  have h10 := check_step (p := p) (n := 9) h9 (thin11x13x15Product 9 Thin19.thin11_13_15_prod_9)
  have h11 := check_step (p := p) (n := 10) h10 (thin11x13x15Product 10 Thin19.thin11_13_15_prod_10)
  have h12 := check_step (p := p) (n := 11) h11 (thin11x13x15Product 11 Thin19.thin11_13_15_prod_11)
  have h13 := check_step (p := p) (n := 12) h12 (thin11x13x15Product 12 Thin19.thin11_13_15_prod_12)
  have h14 := check_step (p := p) (n := 13) h13 (thin11x13x15Product 13 Thin19.thin11_13_15_prod_13)
  have h15 := check_step (p := p) (n := 14) h14 (thin11x13x15Product 14 Thin19.thin11_13_15_prod_14)
  have h16 := check_step (p := p) (n := 15) h15 (thin11x13x15Product 15 Thin19.thin11_13_15_prod_15)
  have h17 := check_step (p := p) (n := 16) h16 (thin11x13x15Product 16 Thin19.thin11_13_15_prod_16)
  have h18 := check_step (p := p) (n := 17) h17 (thin11x13x15Product 17 Thin19.thin11_13_15_prod_17)
  have h19 := check_step (p := p) (n := 18) h18 (thin11x13x15Product 18 Thin19.thin11_13_15_prod_18)
  have h20 := check_step (p := p) (n := 19) h19 (thin11x13x15Product 19 Thin19.thin11_13_15_prod_19)
  have h21 := check_step (p := p) (n := 20) h20 (thin11x13x15Product 20 Thin19.thin11_13_15_prod_20)
  have h22 := check_step (p := p) (n := 21) h21 (thin11x13x15Product 21 Thin19.thin11_13_15_prod_21)
  have h23 := check_step (p := p) (n := 22) h22 (thin11x13x15Product 22 Thin19.thin11_13_15_prod_22)
  have h24 := check_step (p := p) (n := 23) h23 (thin11x13x15Product 23 Thin19.thin11_13_15_prod_23)
  have h25 := check_step (p := p) (n := 24) h24 (thin11x13x15Product 24 Thin19.thin11_13_15_prod_24)
  have h26 := check_step (p := p) (n := 25) h25 (thin11x13x15Product 25 Thin19.thin11_13_15_prod_25)
  have h27 := check_step (p := p) (n := 26) h26 (thin11x13x15Product 26 Thin19.thin11_13_15_prod_26)
  have h28 := check_step (p := p) (n := 27) h27 (thin11x13x15Product 27 Thin19.thin11_13_15_prod_27)
  have h29 := check_step (p := p) (n := 28) h28 (thin11x13x15Product 28 Thin19.thin11_13_15_prod_28)
  have h30 := check_step (p := p) (n := 29) h29 (thin11x13x15Product 29 Thin19.thin11_13_15_prod_29)
  have h31 := check_step (p := p) (n := 30) h30 (thin11x13x15Product 30 Thin19.thin11_13_15_prod_30)
  have h32 := check_step (p := p) (n := 31) h31 (thin11x13x15Product 31 Thin19.thin11_13_15_prod_31)
  have h33 := check_step (p := p) (n := 32) h32 (thin11x13x15Product 32 Thin19.thin11_13_15_prod_32)
  have h34 := check_step (p := p) (n := 33) h33 (thin11x13x15Product 33 Thin19.thin11_13_15_prod_33)
  have h35 := check_step (p := p) (n := 34) h34 (thin11x13x15Product 34 Thin19.thin11_13_15_prod_34)
  have h36 := check_step (p := p) (n := 35) h35 (thin11x13x15Product 35 Thin19.thin11_13_15_prod_35)
  have h37 := check_step (p := p) (n := 36) h36 (thin11x13x15Product 36 Thin19.thin11_13_15_prod_36)
  have h38 := check_step (p := p) (n := 37) h37 (thin11x13x15Product 37 Thin19.thin11_13_15_prod_37)
  have h39 := check_step (p := p) (n := 38) h38 (thin11x13x15Product 38 Thin19.thin11_13_15_prod_38)
  have h40 := check_step (p := p) (n := 39) h39 (thin11x13x15Product 39 Thin19.thin11_13_15_prod_39)
  have h41 := check_step (p := p) (n := 40) h40 (thin11x13x15Product 40 Thin19.thin11_13_15_prod_40)
  have h42 := check_step (p := p) (n := 41) h41 (thin11x13x15Product 41 Thin19.thin11_13_15_prod_41)
  have h43 := check_step (p := p) (n := 42) h42 (thin11x13x15Product 42 Thin19.thin11_13_15_prod_42)
  have h44 := check_step (p := p) (n := 43) h43 (thin11x13x15Product 43 Thin19.thin11_13_15_prod_43)
  have h45 := check_step (p := p) (n := 44) h44 (thin11x13x15Product 44 Thin19.thin11_13_15_prod_44)
  have h46 := check_step (p := p) (n := 45) h45 (thin11x13x15Product 45 Thin19.thin11_13_15_prod_45)
  have h47 := check_step (p := p) (n := 46) h46 (thin11x13x15Product 46 Thin19.thin11_13_15_prod_46)
  have h48 := check_step (p := p) (n := 47) h47 (thin11x13x15Product 47 Thin19.thin11_13_15_prod_47)
  have h49 := check_step (p := p) (n := 48) h48 (thin11x13x15Product 48 Thin19.thin11_13_15_prod_48)
  have h50 := check_step (p := p) (n := 49) h49 (thin11x13x15Product 49 Thin19.thin11_13_15_prod_49)
  have h51 := check_step (p := p) (n := 50) h50 (thin11x13x15Product 50 Thin19.thin11_13_15_prod_50)
  have h52 := check_step (p := p) (n := 51) h51 (thin11x13x15Product 51 Thin19.thin11_13_15_prod_51)
  have h53 := check_step (p := p) (n := 52) h52 (thin11x13x15Product 52 Thin19.thin11_13_15_prod_52)
  have h54 := check_step (p := p) (n := 53) h53 (thin11x13x15Product 53 Thin19.thin11_13_15_prod_53)
  have h55 := check_step (p := p) (n := 54) h54 (thin11x13x15Product 54 Thin19.thin11_13_15_prod_54)
  have h56 := check_step (p := p) (n := 55) h55 (thin11x13x15Product 55 Thin19.thin11_13_15_prod_55)
  have h57 := check_step (p := p) (n := 56) h56 (thin11x13x15Product 56 Thin19.thin11_13_15_prod_56)
  have h58 := check_step (p := p) (n := 57) h57 (thin11x13x15Product 57 Thin19.thin11_13_15_prod_57)
  have h59 := check_step (p := p) (n := 58) h58 (thin11x13x15Product 58 Thin19.thin11_13_15_prod_58)
  have h60 := check_step (p := p) (n := 59) h59 (thin11x13x15Product 59 Thin19.thin11_13_15_prod_59)
  have h61 := check_step (p := p) (n := 60) h60 (thin11x13x15Product 60 Thin19.thin11_13_15_prod_60)
  have h62 := check_step (p := p) (n := 61) h61 (thin11x13x15Product 61 Thin19.thin11_13_15_prod_61)
  have h63 := check_step (p := p) (n := 62) h62 (thin11x13x15Product 62 Thin19.thin11_13_15_prod_62)
  have h64 := check_step (p := p) (n := 63) h63 (thin11x13x15Product 63 Thin19.thin11_13_15_prod_63)
  have h65 := check_step (p := p) (n := 64) h64 (thin11x13x15Product 64 Thin19.thin11_13_15_prod_64)
  have h66 := check_step (p := p) (n := 65) h65 (thin11x13x15Product 65 Thin19.thin11_13_15_prod_65)
  have h67 := check_step (p := p) (n := 66) h66 (thin11x13x15Product 66 Thin19.thin11_13_15_prod_66)
  have h68 := check_step (p := p) (n := 67) h67 (thin11x13x15Product 67 Thin19.thin11_13_15_prod_67)
  have h69 := check_step (p := p) (n := 68) h68 (thin11x13x15Product 68 Thin19.thin11_13_15_prod_68)
  have h70 := check_step (p := p) (n := 69) h69 (thin11x13x15Product 69 Thin19.thin11_13_15_prod_69)
  have h71 := check_step (p := p) (n := 70) h70 (thin11x13x15Product 70 Thin19.thin11_13_15_prod_70)
  have h72 := check_step (p := p) (n := 71) h71 (thin11x13x15Product 71 Thin19.thin11_13_15_prod_71)
  have h73 := check_step (p := p) (n := 72) h72 (thin11x13x15Product 72 Thin19.thin11_13_15_prod_72)
  have h74 := check_step (p := p) (n := 73) h73 (thin11x13x15Product 73 Thin19.thin11_13_15_prod_73)
  have h75 := check_step (p := p) (n := 74) h74 (thin11x13x15Product 74 Thin19.thin11_13_15_prod_74)
  have h76 := check_step (p := p) (n := 75) h75 (thin11x13x15Product 75 Thin19.thin11_13_15_prod_75)
  have h77 := check_step (p := p) (n := 76) h76 (thin11x13x15Product 76 Thin19.thin11_13_15_prod_76)
  have h78 := check_step (p := p) (n := 77) h77 (thin11x13x15Product 77 Thin19.thin11_13_15_prod_77)
  have h79 := check_step (p := p) (n := 78) h78 (thin11x13x15Product 78 Thin19.thin11_13_15_prod_78)
  have h80 := check_step (p := p) (n := 79) h79 (thin11x13x15Product 79 Thin19.thin11_13_15_prod_79)
  have h81 := check_step (p := p) (n := 80) h80 (thin11x13x15Product 80 Thin19.thin11_13_15_prod_80)
  have h82 := check_step (p := p) (n := 81) h81 (thin11x13x15Product 81 Thin19.thin11_13_15_prod_81)
  have h83 := check_step (p := p) (n := 82) h82 (thin11x13x15Product 82 Thin19.thin11_13_15_prod_82)
  have h84 := check_step (p := p) (n := 83) h83 (thin11x13x15Product 83 Thin19.thin11_13_15_prod_83)
  have h85 := check_step (p := p) (n := 84) h84 (thin11x13x15Product 84 Thin19.thin11_13_15_prod_84)
  exact h85
theorem seed_11_13_15 : GridSpan 11 13 15 58 :=
  labels_grid (D:=Q11_13_15_red) (X:=Q11_13_15_xt1) (Y:=Q11_13_15_yt1) (a:=11) (b:=13) (c:=15) (e:=85) (r:=58)
    (by decide) Q11_13_15_old Q11_13_15_xlab Q11_13_15_ylab thin11_13_15_rows Q11_13_15_ub thin11_13_15_prods

#print axioms seed_11_13_15
end RectangularH3.QuotientBinary
