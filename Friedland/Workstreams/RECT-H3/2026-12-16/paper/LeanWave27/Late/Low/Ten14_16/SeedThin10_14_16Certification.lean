import SeedThin10_14_16Old0
import SeedThin10_14_16Old6
import SeedThin10_14_16Bound0
import SeedThin10_14_16Bound40
import PackedLabelsGrid
import CachedReduced
import PackedLabelsThin19
import SeedThin10_14_16Slice0
import SeedThin10_14_16Slice10
import SeedThin10_14_16Slice20
import SeedThin10_14_16Slice30
import SeedThin10_14_16Slice40
import SeedThin10_14_16Slice50
import SeedThin10_14_16Slice60
import SeedThin10_14_16Slice70
import SeedThin10_14_16Slice80
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
abbrev Q10_14_16 : Data := Thin19.Q10_14_16
abbrev Q10_14_16_red : Reduced := Thin19.Q10_14_16_red
abbrev Q10_14_16_xt1 : FastBinary.Tree := Thin19.Q10_14_16_xt1
abbrev Q10_14_16_yt1 : FastBinary.Tree := Thin19.Q10_14_16_yt1
theorem Q10_14_16_old : checkOld Q10_14_16 10 14 81 59 = true := by
  apply FastBinary.checkRange_complete
  change ∀ i < 10, Thin19.Q10_14_16_oldAt i = true
  have h0 := check_zero Thin19.Q10_14_16_oldAt
  have h1 := check_step (p:=Thin19.Q10_14_16_oldAt) (n:=0) h0 Thin19.Q10_14_16_oldAt0
  have h2 := check_step (p:=Thin19.Q10_14_16_oldAt) (n:=1) h1 Thin19.Q10_14_16_oldAt1
  have h3 := check_step (p:=Thin19.Q10_14_16_oldAt) (n:=2) h2 Thin19.Q10_14_16_oldAt2
  have h4 := check_step (p:=Thin19.Q10_14_16_oldAt) (n:=3) h3 Thin19.Q10_14_16_oldAt3
  have h5 := check_step (p:=Thin19.Q10_14_16_oldAt) (n:=4) h4 Thin19.Q10_14_16_oldAt4
  have h6 := check_step (p:=Thin19.Q10_14_16_oldAt) (n:=5) h5 Thin19.Q10_14_16_oldAt5
  have h7 := check_step (p:=Thin19.Q10_14_16_oldAt) (n:=6) h6 Thin19.Q10_14_16_oldAt6
  have h8 := check_step (p:=Thin19.Q10_14_16_oldAt) (n:=7) h7 Thin19.Q10_14_16_oldAt7
  have h9 := check_step (p:=Thin19.Q10_14_16_oldAt) (n:=8) h8 Thin19.Q10_14_16_oldAt8
  have h10 := check_step (p:=Thin19.Q10_14_16_oldAt) (n:=9) h9 Thin19.Q10_14_16_oldAt9
  exact h10
theorem Q10_14_16_ub : checksBounds Q10_14_16 1296 10 14 59 = true := by
  apply FastBinary.checkRange_complete
  change ∀ i < 59, Thin19.Q10_14_16_boundAt i = true
  have h0 := check_zero Thin19.Q10_14_16_boundAt
  have h1 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=0) h0 Thin19.Q10_14_16_boundAt0
  have h2 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=1) h1 Thin19.Q10_14_16_boundAt1
  have h3 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=2) h2 Thin19.Q10_14_16_boundAt2
  have h4 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=3) h3 Thin19.Q10_14_16_boundAt3
  have h5 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=4) h4 Thin19.Q10_14_16_boundAt4
  have h6 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=5) h5 Thin19.Q10_14_16_boundAt5
  have h7 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=6) h6 Thin19.Q10_14_16_boundAt6
  have h8 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=7) h7 Thin19.Q10_14_16_boundAt7
  have h9 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=8) h8 Thin19.Q10_14_16_boundAt8
  have h10 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=9) h9 Thin19.Q10_14_16_boundAt9
  have h11 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=10) h10 Thin19.Q10_14_16_boundAt10
  have h12 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=11) h11 Thin19.Q10_14_16_boundAt11
  have h13 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=12) h12 Thin19.Q10_14_16_boundAt12
  have h14 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=13) h13 Thin19.Q10_14_16_boundAt13
  have h15 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=14) h14 Thin19.Q10_14_16_boundAt14
  have h16 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=15) h15 Thin19.Q10_14_16_boundAt15
  have h17 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=16) h16 Thin19.Q10_14_16_boundAt16
  have h18 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=17) h17 Thin19.Q10_14_16_boundAt17
  have h19 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=18) h18 Thin19.Q10_14_16_boundAt18
  have h20 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=19) h19 Thin19.Q10_14_16_boundAt19
  have h21 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=20) h20 Thin19.Q10_14_16_boundAt20
  have h22 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=21) h21 Thin19.Q10_14_16_boundAt21
  have h23 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=22) h22 Thin19.Q10_14_16_boundAt22
  have h24 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=23) h23 Thin19.Q10_14_16_boundAt23
  have h25 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=24) h24 Thin19.Q10_14_16_boundAt24
  have h26 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=25) h25 Thin19.Q10_14_16_boundAt25
  have h27 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=26) h26 Thin19.Q10_14_16_boundAt26
  have h28 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=27) h27 Thin19.Q10_14_16_boundAt27
  have h29 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=28) h28 Thin19.Q10_14_16_boundAt28
  have h30 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=29) h29 Thin19.Q10_14_16_boundAt29
  have h31 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=30) h30 Thin19.Q10_14_16_boundAt30
  have h32 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=31) h31 Thin19.Q10_14_16_boundAt31
  have h33 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=32) h32 Thin19.Q10_14_16_boundAt32
  have h34 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=33) h33 Thin19.Q10_14_16_boundAt33
  have h35 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=34) h34 Thin19.Q10_14_16_boundAt34
  have h36 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=35) h35 Thin19.Q10_14_16_boundAt35
  have h37 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=36) h36 Thin19.Q10_14_16_boundAt36
  have h38 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=37) h37 Thin19.Q10_14_16_boundAt37
  have h39 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=38) h38 Thin19.Q10_14_16_boundAt38
  have h40 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=39) h39 Thin19.Q10_14_16_boundAt39
  have h41 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=40) h40 Thin19.Q10_14_16_boundAt40
  have h42 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=41) h41 Thin19.Q10_14_16_boundAt41
  have h43 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=42) h42 Thin19.Q10_14_16_boundAt42
  have h44 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=43) h43 Thin19.Q10_14_16_boundAt43
  have h45 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=44) h44 Thin19.Q10_14_16_boundAt44
  have h46 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=45) h45 Thin19.Q10_14_16_boundAt45
  have h47 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=46) h46 Thin19.Q10_14_16_boundAt46
  have h48 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=47) h47 Thin19.Q10_14_16_boundAt47
  have h49 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=48) h48 Thin19.Q10_14_16_boundAt48
  have h50 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=49) h49 Thin19.Q10_14_16_boundAt49
  have h51 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=50) h50 Thin19.Q10_14_16_boundAt50
  have h52 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=51) h51 Thin19.Q10_14_16_boundAt51
  have h53 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=52) h52 Thin19.Q10_14_16_boundAt52
  have h54 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=53) h53 Thin19.Q10_14_16_boundAt53
  have h55 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=54) h54 Thin19.Q10_14_16_boundAt54
  have h56 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=55) h55 Thin19.Q10_14_16_boundAt55
  have h57 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=56) h56 Thin19.Q10_14_16_boundAt56
  have h58 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=57) h57 Thin19.Q10_14_16_boundAt57
  have h59 := check_step (p:=Thin19.Q10_14_16_boundAt) (n:=58) h58 Thin19.Q10_14_16_boundAt58
  exact h59
theorem Q10_14_16_xlab : labelsCheck Q10_14_16.x Q10_14_16_xt1 10 59 = true := by kernel_bool_refl
theorem Q10_14_16_ylab : labelsCheck Q10_14_16.y Q10_14_16_yt1 14 59 = true := by kernel_bool_refl
end RectangularH3.QuotientBinary

namespace RectangularH3.QuotientBinary
namespace Thin19
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

-- The arithmetic shards import only the binary core and one copy of the
-- data; these equalities identify that copy with the wider verifier's data.
private theorem sameD :
    Q10_14_16_red = RectangularH3.QuotientBinary.Q10_14_16_red := rfl
private theorem sameX :
    Q10_14_16_xt1 = RectangularH3.QuotientBinary.Q10_14_16_xt1 := rfl
private theorem sameY :
    Q10_14_16_yt1 = RectangularH3.QuotientBinary.Q10_14_16_yt1 := rfl

private theorem sameRow (D : Reduced) (X Y : FastBinary.Tree) (a b q : Nat) :
    labelsRow D X Y a b q = RectangularH3.QuotientBinary.labelsRow D X Y a b q := rfl

private theorem sameProduct (D : Reduced) (W a b c r q : Nat) :
    labelsProductCheck D W a b c r q =
    RectangularH3.QuotientBinary.labelsProductCheck D W a b c r q := rfl
end Thin19

theorem thin10x14x16Row (q : Nat)
    (h : Thin19.labelsRow Thin19.Q10_14_16_red Thin19.Q10_14_16_xt1
        Thin19.Q10_14_16_yt1 10 14 q = true) :
    labelsRow Q10_14_16_red Q10_14_16_xt1 Q10_14_16_yt1 10 14 q = true := by
  rw [Thin19.sameD, Thin19.sameX, Thin19.sameY, Thin19.sameRow] at h
  exact h

theorem thin10x14x16Product (q : Nat)
    (h : Thin19.labelsProductCheck Thin19.Q10_14_16_red 1296 10 14 16 59 q = true) :
    labelsProductCheck Q10_14_16_red 1296 10 14 16 59 q = true := by
  rw [Thin19.sameD, Thin19.sameProduct] at h
  exact h

#print axioms thin10x14x16Row
#print axioms thin10x14x16Product
end RectangularH3.QuotientBinary

namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem thin10_14_16_rows : ∀ q < 81, labelsRow Q10_14_16_red Q10_14_16_xt1 Q10_14_16_yt1 10 14 q = true := by
  let p : Nat → Bool := labelsRow Q10_14_16_red Q10_14_16_xt1 Q10_14_16_yt1 10 14
  have h0 := check_zero p
  have h1 := check_step (p := p) (n := 0) h0 (thin10x14x16Row 0 Thin19.thin10_14_16_row_0)
  have h2 := check_step (p := p) (n := 1) h1 (thin10x14x16Row 1 Thin19.thin10_14_16_row_1)
  have h3 := check_step (p := p) (n := 2) h2 (thin10x14x16Row 2 Thin19.thin10_14_16_row_2)
  have h4 := check_step (p := p) (n := 3) h3 (thin10x14x16Row 3 Thin19.thin10_14_16_row_3)
  have h5 := check_step (p := p) (n := 4) h4 (thin10x14x16Row 4 Thin19.thin10_14_16_row_4)
  have h6 := check_step (p := p) (n := 5) h5 (thin10x14x16Row 5 Thin19.thin10_14_16_row_5)
  have h7 := check_step (p := p) (n := 6) h6 (thin10x14x16Row 6 Thin19.thin10_14_16_row_6)
  have h8 := check_step (p := p) (n := 7) h7 (thin10x14x16Row 7 Thin19.thin10_14_16_row_7)
  have h9 := check_step (p := p) (n := 8) h8 (thin10x14x16Row 8 Thin19.thin10_14_16_row_8)
  have h10 := check_step (p := p) (n := 9) h9 (thin10x14x16Row 9 Thin19.thin10_14_16_row_9)
  have h11 := check_step (p := p) (n := 10) h10 (thin10x14x16Row 10 Thin19.thin10_14_16_row_10)
  have h12 := check_step (p := p) (n := 11) h11 (thin10x14x16Row 11 Thin19.thin10_14_16_row_11)
  have h13 := check_step (p := p) (n := 12) h12 (thin10x14x16Row 12 Thin19.thin10_14_16_row_12)
  have h14 := check_step (p := p) (n := 13) h13 (thin10x14x16Row 13 Thin19.thin10_14_16_row_13)
  have h15 := check_step (p := p) (n := 14) h14 (thin10x14x16Row 14 Thin19.thin10_14_16_row_14)
  have h16 := check_step (p := p) (n := 15) h15 (thin10x14x16Row 15 Thin19.thin10_14_16_row_15)
  have h17 := check_step (p := p) (n := 16) h16 (thin10x14x16Row 16 Thin19.thin10_14_16_row_16)
  have h18 := check_step (p := p) (n := 17) h17 (thin10x14x16Row 17 Thin19.thin10_14_16_row_17)
  have h19 := check_step (p := p) (n := 18) h18 (thin10x14x16Row 18 Thin19.thin10_14_16_row_18)
  have h20 := check_step (p := p) (n := 19) h19 (thin10x14x16Row 19 Thin19.thin10_14_16_row_19)
  have h21 := check_step (p := p) (n := 20) h20 (thin10x14x16Row 20 Thin19.thin10_14_16_row_20)
  have h22 := check_step (p := p) (n := 21) h21 (thin10x14x16Row 21 Thin19.thin10_14_16_row_21)
  have h23 := check_step (p := p) (n := 22) h22 (thin10x14x16Row 22 Thin19.thin10_14_16_row_22)
  have h24 := check_step (p := p) (n := 23) h23 (thin10x14x16Row 23 Thin19.thin10_14_16_row_23)
  have h25 := check_step (p := p) (n := 24) h24 (thin10x14x16Row 24 Thin19.thin10_14_16_row_24)
  have h26 := check_step (p := p) (n := 25) h25 (thin10x14x16Row 25 Thin19.thin10_14_16_row_25)
  have h27 := check_step (p := p) (n := 26) h26 (thin10x14x16Row 26 Thin19.thin10_14_16_row_26)
  have h28 := check_step (p := p) (n := 27) h27 (thin10x14x16Row 27 Thin19.thin10_14_16_row_27)
  have h29 := check_step (p := p) (n := 28) h28 (thin10x14x16Row 28 Thin19.thin10_14_16_row_28)
  have h30 := check_step (p := p) (n := 29) h29 (thin10x14x16Row 29 Thin19.thin10_14_16_row_29)
  have h31 := check_step (p := p) (n := 30) h30 (thin10x14x16Row 30 Thin19.thin10_14_16_row_30)
  have h32 := check_step (p := p) (n := 31) h31 (thin10x14x16Row 31 Thin19.thin10_14_16_row_31)
  have h33 := check_step (p := p) (n := 32) h32 (thin10x14x16Row 32 Thin19.thin10_14_16_row_32)
  have h34 := check_step (p := p) (n := 33) h33 (thin10x14x16Row 33 Thin19.thin10_14_16_row_33)
  have h35 := check_step (p := p) (n := 34) h34 (thin10x14x16Row 34 Thin19.thin10_14_16_row_34)
  have h36 := check_step (p := p) (n := 35) h35 (thin10x14x16Row 35 Thin19.thin10_14_16_row_35)
  have h37 := check_step (p := p) (n := 36) h36 (thin10x14x16Row 36 Thin19.thin10_14_16_row_36)
  have h38 := check_step (p := p) (n := 37) h37 (thin10x14x16Row 37 Thin19.thin10_14_16_row_37)
  have h39 := check_step (p := p) (n := 38) h38 (thin10x14x16Row 38 Thin19.thin10_14_16_row_38)
  have h40 := check_step (p := p) (n := 39) h39 (thin10x14x16Row 39 Thin19.thin10_14_16_row_39)
  have h41 := check_step (p := p) (n := 40) h40 (thin10x14x16Row 40 Thin19.thin10_14_16_row_40)
  have h42 := check_step (p := p) (n := 41) h41 (thin10x14x16Row 41 Thin19.thin10_14_16_row_41)
  have h43 := check_step (p := p) (n := 42) h42 (thin10x14x16Row 42 Thin19.thin10_14_16_row_42)
  have h44 := check_step (p := p) (n := 43) h43 (thin10x14x16Row 43 Thin19.thin10_14_16_row_43)
  have h45 := check_step (p := p) (n := 44) h44 (thin10x14x16Row 44 Thin19.thin10_14_16_row_44)
  have h46 := check_step (p := p) (n := 45) h45 (thin10x14x16Row 45 Thin19.thin10_14_16_row_45)
  have h47 := check_step (p := p) (n := 46) h46 (thin10x14x16Row 46 Thin19.thin10_14_16_row_46)
  have h48 := check_step (p := p) (n := 47) h47 (thin10x14x16Row 47 Thin19.thin10_14_16_row_47)
  have h49 := check_step (p := p) (n := 48) h48 (thin10x14x16Row 48 Thin19.thin10_14_16_row_48)
  have h50 := check_step (p := p) (n := 49) h49 (thin10x14x16Row 49 Thin19.thin10_14_16_row_49)
  have h51 := check_step (p := p) (n := 50) h50 (thin10x14x16Row 50 Thin19.thin10_14_16_row_50)
  have h52 := check_step (p := p) (n := 51) h51 (thin10x14x16Row 51 Thin19.thin10_14_16_row_51)
  have h53 := check_step (p := p) (n := 52) h52 (thin10x14x16Row 52 Thin19.thin10_14_16_row_52)
  have h54 := check_step (p := p) (n := 53) h53 (thin10x14x16Row 53 Thin19.thin10_14_16_row_53)
  have h55 := check_step (p := p) (n := 54) h54 (thin10x14x16Row 54 Thin19.thin10_14_16_row_54)
  have h56 := check_step (p := p) (n := 55) h55 (thin10x14x16Row 55 Thin19.thin10_14_16_row_55)
  have h57 := check_step (p := p) (n := 56) h56 (thin10x14x16Row 56 Thin19.thin10_14_16_row_56)
  have h58 := check_step (p := p) (n := 57) h57 (thin10x14x16Row 57 Thin19.thin10_14_16_row_57)
  have h59 := check_step (p := p) (n := 58) h58 (thin10x14x16Row 58 Thin19.thin10_14_16_row_58)
  have h60 := check_step (p := p) (n := 59) h59 (thin10x14x16Row 59 Thin19.thin10_14_16_row_59)
  have h61 := check_step (p := p) (n := 60) h60 (thin10x14x16Row 60 Thin19.thin10_14_16_row_60)
  have h62 := check_step (p := p) (n := 61) h61 (thin10x14x16Row 61 Thin19.thin10_14_16_row_61)
  have h63 := check_step (p := p) (n := 62) h62 (thin10x14x16Row 62 Thin19.thin10_14_16_row_62)
  have h64 := check_step (p := p) (n := 63) h63 (thin10x14x16Row 63 Thin19.thin10_14_16_row_63)
  have h65 := check_step (p := p) (n := 64) h64 (thin10x14x16Row 64 Thin19.thin10_14_16_row_64)
  have h66 := check_step (p := p) (n := 65) h65 (thin10x14x16Row 65 Thin19.thin10_14_16_row_65)
  have h67 := check_step (p := p) (n := 66) h66 (thin10x14x16Row 66 Thin19.thin10_14_16_row_66)
  have h68 := check_step (p := p) (n := 67) h67 (thin10x14x16Row 67 Thin19.thin10_14_16_row_67)
  have h69 := check_step (p := p) (n := 68) h68 (thin10x14x16Row 68 Thin19.thin10_14_16_row_68)
  have h70 := check_step (p := p) (n := 69) h69 (thin10x14x16Row 69 Thin19.thin10_14_16_row_69)
  have h71 := check_step (p := p) (n := 70) h70 (thin10x14x16Row 70 Thin19.thin10_14_16_row_70)
  have h72 := check_step (p := p) (n := 71) h71 (thin10x14x16Row 71 Thin19.thin10_14_16_row_71)
  have h73 := check_step (p := p) (n := 72) h72 (thin10x14x16Row 72 Thin19.thin10_14_16_row_72)
  have h74 := check_step (p := p) (n := 73) h73 (thin10x14x16Row 73 Thin19.thin10_14_16_row_73)
  have h75 := check_step (p := p) (n := 74) h74 (thin10x14x16Row 74 Thin19.thin10_14_16_row_74)
  have h76 := check_step (p := p) (n := 75) h75 (thin10x14x16Row 75 Thin19.thin10_14_16_row_75)
  have h77 := check_step (p := p) (n := 76) h76 (thin10x14x16Row 76 Thin19.thin10_14_16_row_76)
  have h78 := check_step (p := p) (n := 77) h77 (thin10x14x16Row 77 Thin19.thin10_14_16_row_77)
  have h79 := check_step (p := p) (n := 78) h78 (thin10x14x16Row 78 Thin19.thin10_14_16_row_78)
  have h80 := check_step (p := p) (n := 79) h79 (thin10x14x16Row 79 Thin19.thin10_14_16_row_79)
  have h81 := check_step (p := p) (n := 80) h80 (thin10x14x16Row 80 Thin19.thin10_14_16_row_80)
  exact h81
theorem thin10_14_16_prods : ∀ q < 81, labelsProductCheck Q10_14_16_red 1296 10 14 16 59 q = true := by
  let p : Nat → Bool := labelsProductCheck Q10_14_16_red 1296 10 14 16 59
  have h0 := check_zero p
  have h1 := check_step (p := p) (n := 0) h0 (thin10x14x16Product 0 Thin19.thin10_14_16_prod_0)
  have h2 := check_step (p := p) (n := 1) h1 (thin10x14x16Product 1 Thin19.thin10_14_16_prod_1)
  have h3 := check_step (p := p) (n := 2) h2 (thin10x14x16Product 2 Thin19.thin10_14_16_prod_2)
  have h4 := check_step (p := p) (n := 3) h3 (thin10x14x16Product 3 Thin19.thin10_14_16_prod_3)
  have h5 := check_step (p := p) (n := 4) h4 (thin10x14x16Product 4 Thin19.thin10_14_16_prod_4)
  have h6 := check_step (p := p) (n := 5) h5 (thin10x14x16Product 5 Thin19.thin10_14_16_prod_5)
  have h7 := check_step (p := p) (n := 6) h6 (thin10x14x16Product 6 Thin19.thin10_14_16_prod_6)
  have h8 := check_step (p := p) (n := 7) h7 (thin10x14x16Product 7 Thin19.thin10_14_16_prod_7)
  have h9 := check_step (p := p) (n := 8) h8 (thin10x14x16Product 8 Thin19.thin10_14_16_prod_8)
  have h10 := check_step (p := p) (n := 9) h9 (thin10x14x16Product 9 Thin19.thin10_14_16_prod_9)
  have h11 := check_step (p := p) (n := 10) h10 (thin10x14x16Product 10 Thin19.thin10_14_16_prod_10)
  have h12 := check_step (p := p) (n := 11) h11 (thin10x14x16Product 11 Thin19.thin10_14_16_prod_11)
  have h13 := check_step (p := p) (n := 12) h12 (thin10x14x16Product 12 Thin19.thin10_14_16_prod_12)
  have h14 := check_step (p := p) (n := 13) h13 (thin10x14x16Product 13 Thin19.thin10_14_16_prod_13)
  have h15 := check_step (p := p) (n := 14) h14 (thin10x14x16Product 14 Thin19.thin10_14_16_prod_14)
  have h16 := check_step (p := p) (n := 15) h15 (thin10x14x16Product 15 Thin19.thin10_14_16_prod_15)
  have h17 := check_step (p := p) (n := 16) h16 (thin10x14x16Product 16 Thin19.thin10_14_16_prod_16)
  have h18 := check_step (p := p) (n := 17) h17 (thin10x14x16Product 17 Thin19.thin10_14_16_prod_17)
  have h19 := check_step (p := p) (n := 18) h18 (thin10x14x16Product 18 Thin19.thin10_14_16_prod_18)
  have h20 := check_step (p := p) (n := 19) h19 (thin10x14x16Product 19 Thin19.thin10_14_16_prod_19)
  have h21 := check_step (p := p) (n := 20) h20 (thin10x14x16Product 20 Thin19.thin10_14_16_prod_20)
  have h22 := check_step (p := p) (n := 21) h21 (thin10x14x16Product 21 Thin19.thin10_14_16_prod_21)
  have h23 := check_step (p := p) (n := 22) h22 (thin10x14x16Product 22 Thin19.thin10_14_16_prod_22)
  have h24 := check_step (p := p) (n := 23) h23 (thin10x14x16Product 23 Thin19.thin10_14_16_prod_23)
  have h25 := check_step (p := p) (n := 24) h24 (thin10x14x16Product 24 Thin19.thin10_14_16_prod_24)
  have h26 := check_step (p := p) (n := 25) h25 (thin10x14x16Product 25 Thin19.thin10_14_16_prod_25)
  have h27 := check_step (p := p) (n := 26) h26 (thin10x14x16Product 26 Thin19.thin10_14_16_prod_26)
  have h28 := check_step (p := p) (n := 27) h27 (thin10x14x16Product 27 Thin19.thin10_14_16_prod_27)
  have h29 := check_step (p := p) (n := 28) h28 (thin10x14x16Product 28 Thin19.thin10_14_16_prod_28)
  have h30 := check_step (p := p) (n := 29) h29 (thin10x14x16Product 29 Thin19.thin10_14_16_prod_29)
  have h31 := check_step (p := p) (n := 30) h30 (thin10x14x16Product 30 Thin19.thin10_14_16_prod_30)
  have h32 := check_step (p := p) (n := 31) h31 (thin10x14x16Product 31 Thin19.thin10_14_16_prod_31)
  have h33 := check_step (p := p) (n := 32) h32 (thin10x14x16Product 32 Thin19.thin10_14_16_prod_32)
  have h34 := check_step (p := p) (n := 33) h33 (thin10x14x16Product 33 Thin19.thin10_14_16_prod_33)
  have h35 := check_step (p := p) (n := 34) h34 (thin10x14x16Product 34 Thin19.thin10_14_16_prod_34)
  have h36 := check_step (p := p) (n := 35) h35 (thin10x14x16Product 35 Thin19.thin10_14_16_prod_35)
  have h37 := check_step (p := p) (n := 36) h36 (thin10x14x16Product 36 Thin19.thin10_14_16_prod_36)
  have h38 := check_step (p := p) (n := 37) h37 (thin10x14x16Product 37 Thin19.thin10_14_16_prod_37)
  have h39 := check_step (p := p) (n := 38) h38 (thin10x14x16Product 38 Thin19.thin10_14_16_prod_38)
  have h40 := check_step (p := p) (n := 39) h39 (thin10x14x16Product 39 Thin19.thin10_14_16_prod_39)
  have h41 := check_step (p := p) (n := 40) h40 (thin10x14x16Product 40 Thin19.thin10_14_16_prod_40)
  have h42 := check_step (p := p) (n := 41) h41 (thin10x14x16Product 41 Thin19.thin10_14_16_prod_41)
  have h43 := check_step (p := p) (n := 42) h42 (thin10x14x16Product 42 Thin19.thin10_14_16_prod_42)
  have h44 := check_step (p := p) (n := 43) h43 (thin10x14x16Product 43 Thin19.thin10_14_16_prod_43)
  have h45 := check_step (p := p) (n := 44) h44 (thin10x14x16Product 44 Thin19.thin10_14_16_prod_44)
  have h46 := check_step (p := p) (n := 45) h45 (thin10x14x16Product 45 Thin19.thin10_14_16_prod_45)
  have h47 := check_step (p := p) (n := 46) h46 (thin10x14x16Product 46 Thin19.thin10_14_16_prod_46)
  have h48 := check_step (p := p) (n := 47) h47 (thin10x14x16Product 47 Thin19.thin10_14_16_prod_47)
  have h49 := check_step (p := p) (n := 48) h48 (thin10x14x16Product 48 Thin19.thin10_14_16_prod_48)
  have h50 := check_step (p := p) (n := 49) h49 (thin10x14x16Product 49 Thin19.thin10_14_16_prod_49)
  have h51 := check_step (p := p) (n := 50) h50 (thin10x14x16Product 50 Thin19.thin10_14_16_prod_50)
  have h52 := check_step (p := p) (n := 51) h51 (thin10x14x16Product 51 Thin19.thin10_14_16_prod_51)
  have h53 := check_step (p := p) (n := 52) h52 (thin10x14x16Product 52 Thin19.thin10_14_16_prod_52)
  have h54 := check_step (p := p) (n := 53) h53 (thin10x14x16Product 53 Thin19.thin10_14_16_prod_53)
  have h55 := check_step (p := p) (n := 54) h54 (thin10x14x16Product 54 Thin19.thin10_14_16_prod_54)
  have h56 := check_step (p := p) (n := 55) h55 (thin10x14x16Product 55 Thin19.thin10_14_16_prod_55)
  have h57 := check_step (p := p) (n := 56) h56 (thin10x14x16Product 56 Thin19.thin10_14_16_prod_56)
  have h58 := check_step (p := p) (n := 57) h57 (thin10x14x16Product 57 Thin19.thin10_14_16_prod_57)
  have h59 := check_step (p := p) (n := 58) h58 (thin10x14x16Product 58 Thin19.thin10_14_16_prod_58)
  have h60 := check_step (p := p) (n := 59) h59 (thin10x14x16Product 59 Thin19.thin10_14_16_prod_59)
  have h61 := check_step (p := p) (n := 60) h60 (thin10x14x16Product 60 Thin19.thin10_14_16_prod_60)
  have h62 := check_step (p := p) (n := 61) h61 (thin10x14x16Product 61 Thin19.thin10_14_16_prod_61)
  have h63 := check_step (p := p) (n := 62) h62 (thin10x14x16Product 62 Thin19.thin10_14_16_prod_62)
  have h64 := check_step (p := p) (n := 63) h63 (thin10x14x16Product 63 Thin19.thin10_14_16_prod_63)
  have h65 := check_step (p := p) (n := 64) h64 (thin10x14x16Product 64 Thin19.thin10_14_16_prod_64)
  have h66 := check_step (p := p) (n := 65) h65 (thin10x14x16Product 65 Thin19.thin10_14_16_prod_65)
  have h67 := check_step (p := p) (n := 66) h66 (thin10x14x16Product 66 Thin19.thin10_14_16_prod_66)
  have h68 := check_step (p := p) (n := 67) h67 (thin10x14x16Product 67 Thin19.thin10_14_16_prod_67)
  have h69 := check_step (p := p) (n := 68) h68 (thin10x14x16Product 68 Thin19.thin10_14_16_prod_68)
  have h70 := check_step (p := p) (n := 69) h69 (thin10x14x16Product 69 Thin19.thin10_14_16_prod_69)
  have h71 := check_step (p := p) (n := 70) h70 (thin10x14x16Product 70 Thin19.thin10_14_16_prod_70)
  have h72 := check_step (p := p) (n := 71) h71 (thin10x14x16Product 71 Thin19.thin10_14_16_prod_71)
  have h73 := check_step (p := p) (n := 72) h72 (thin10x14x16Product 72 Thin19.thin10_14_16_prod_72)
  have h74 := check_step (p := p) (n := 73) h73 (thin10x14x16Product 73 Thin19.thin10_14_16_prod_73)
  have h75 := check_step (p := p) (n := 74) h74 (thin10x14x16Product 74 Thin19.thin10_14_16_prod_74)
  have h76 := check_step (p := p) (n := 75) h75 (thin10x14x16Product 75 Thin19.thin10_14_16_prod_75)
  have h77 := check_step (p := p) (n := 76) h76 (thin10x14x16Product 76 Thin19.thin10_14_16_prod_76)
  have h78 := check_step (p := p) (n := 77) h77 (thin10x14x16Product 77 Thin19.thin10_14_16_prod_77)
  have h79 := check_step (p := p) (n := 78) h78 (thin10x14x16Product 78 Thin19.thin10_14_16_prod_78)
  have h80 := check_step (p := p) (n := 79) h79 (thin10x14x16Product 79 Thin19.thin10_14_16_prod_79)
  have h81 := check_step (p := p) (n := 80) h80 (thin10x14x16Product 80 Thin19.thin10_14_16_prod_80)
  exact h81
theorem seed_10_14_16 : GridSpan 10 14 16 59 :=
  labels_grid (D:=Q10_14_16_red) (X:=Q10_14_16_xt1) (Y:=Q10_14_16_yt1) (a:=10) (b:=14) (c:=16) (e:=81) (r:=59)
    (by decide) Q10_14_16_old Q10_14_16_xlab Q10_14_16_ylab thin10_14_16_rows Q10_14_16_ub thin10_14_16_prods

#print axioms seed_10_14_16
end RectangularH3.QuotientBinary
