import SeedThin10_25_29Old0
import SeedThin10_25_29Old3
import SeedThin10_25_29Old6
import SeedThin10_25_29Old9
import SeedThin10_25_29Bound0
import SeedThin10_25_29Bound40
import SeedThin10_25_29Bound80
import PackedLabelsGrid
import CachedReduced
import PackedLabelsThin19
import SeedThin10_25_29Slice0
import SeedThin10_25_29Slice10
import SeedThin10_25_29Slice20
import SeedThin10_25_29Slice30
import SeedThin10_25_29Slice40
import SeedThin10_25_29Slice50
import SeedThin10_25_29Slice60
import SeedThin10_25_29Slice70
import SeedThin10_25_29Slice80
import SeedThin10_25_29Slice90
import SeedThin10_25_29Slice100
import SeedThin10_25_29Slice110
import SeedThin10_25_29Slice120
import SeedThin10_25_29Slice130
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
abbrev Q10_25_29 : Data := Thin19.Q10_25_29
abbrev Q10_25_29_red : Reduced := Thin19.Q10_25_29_red
abbrev Q10_25_29_xt1 : FastBinary.Tree := Thin19.Q10_25_29_xt1
abbrev Q10_25_29_yt1 : FastBinary.Tree := Thin19.Q10_25_29_yt1
theorem Q10_25_29_old : checkOld Q10_25_29 10 25 133 117 = true := by
  apply FastBinary.checkRange_complete
  change ∀ i < 10, Thin19.Q10_25_29_oldAt i = true
  have h0 := check_zero Thin19.Q10_25_29_oldAt
  have h1 := check_step (p:=Thin19.Q10_25_29_oldAt) (n:=0) h0 Thin19.Q10_25_29_oldAt0
  have h2 := check_step (p:=Thin19.Q10_25_29_oldAt) (n:=1) h1 Thin19.Q10_25_29_oldAt1
  have h3 := check_step (p:=Thin19.Q10_25_29_oldAt) (n:=2) h2 Thin19.Q10_25_29_oldAt2
  have h4 := check_step (p:=Thin19.Q10_25_29_oldAt) (n:=3) h3 Thin19.Q10_25_29_oldAt3
  have h5 := check_step (p:=Thin19.Q10_25_29_oldAt) (n:=4) h4 Thin19.Q10_25_29_oldAt4
  have h6 := check_step (p:=Thin19.Q10_25_29_oldAt) (n:=5) h5 Thin19.Q10_25_29_oldAt5
  have h7 := check_step (p:=Thin19.Q10_25_29_oldAt) (n:=6) h6 Thin19.Q10_25_29_oldAt6
  have h8 := check_step (p:=Thin19.Q10_25_29_oldAt) (n:=7) h7 Thin19.Q10_25_29_oldAt7
  have h9 := check_step (p:=Thin19.Q10_25_29_oldAt) (n:=8) h8 Thin19.Q10_25_29_oldAt8
  have h10 := check_step (p:=Thin19.Q10_25_29_oldAt) (n:=9) h9 Thin19.Q10_25_29_oldAt9
  exact h10
theorem Q10_25_29_ub : checksBounds Q10_25_29 3857 10 25 117 = true := by
  apply FastBinary.checkRange_complete
  change ∀ i < 117, Thin19.Q10_25_29_boundAt i = true
  have h0 := check_zero Thin19.Q10_25_29_boundAt
  have h1 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=0) h0 Thin19.Q10_25_29_boundAt0
  have h2 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=1) h1 Thin19.Q10_25_29_boundAt1
  have h3 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=2) h2 Thin19.Q10_25_29_boundAt2
  have h4 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=3) h3 Thin19.Q10_25_29_boundAt3
  have h5 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=4) h4 Thin19.Q10_25_29_boundAt4
  have h6 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=5) h5 Thin19.Q10_25_29_boundAt5
  have h7 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=6) h6 Thin19.Q10_25_29_boundAt6
  have h8 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=7) h7 Thin19.Q10_25_29_boundAt7
  have h9 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=8) h8 Thin19.Q10_25_29_boundAt8
  have h10 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=9) h9 Thin19.Q10_25_29_boundAt9
  have h11 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=10) h10 Thin19.Q10_25_29_boundAt10
  have h12 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=11) h11 Thin19.Q10_25_29_boundAt11
  have h13 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=12) h12 Thin19.Q10_25_29_boundAt12
  have h14 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=13) h13 Thin19.Q10_25_29_boundAt13
  have h15 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=14) h14 Thin19.Q10_25_29_boundAt14
  have h16 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=15) h15 Thin19.Q10_25_29_boundAt15
  have h17 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=16) h16 Thin19.Q10_25_29_boundAt16
  have h18 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=17) h17 Thin19.Q10_25_29_boundAt17
  have h19 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=18) h18 Thin19.Q10_25_29_boundAt18
  have h20 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=19) h19 Thin19.Q10_25_29_boundAt19
  have h21 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=20) h20 Thin19.Q10_25_29_boundAt20
  have h22 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=21) h21 Thin19.Q10_25_29_boundAt21
  have h23 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=22) h22 Thin19.Q10_25_29_boundAt22
  have h24 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=23) h23 Thin19.Q10_25_29_boundAt23
  have h25 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=24) h24 Thin19.Q10_25_29_boundAt24
  have h26 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=25) h25 Thin19.Q10_25_29_boundAt25
  have h27 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=26) h26 Thin19.Q10_25_29_boundAt26
  have h28 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=27) h27 Thin19.Q10_25_29_boundAt27
  have h29 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=28) h28 Thin19.Q10_25_29_boundAt28
  have h30 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=29) h29 Thin19.Q10_25_29_boundAt29
  have h31 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=30) h30 Thin19.Q10_25_29_boundAt30
  have h32 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=31) h31 Thin19.Q10_25_29_boundAt31
  have h33 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=32) h32 Thin19.Q10_25_29_boundAt32
  have h34 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=33) h33 Thin19.Q10_25_29_boundAt33
  have h35 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=34) h34 Thin19.Q10_25_29_boundAt34
  have h36 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=35) h35 Thin19.Q10_25_29_boundAt35
  have h37 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=36) h36 Thin19.Q10_25_29_boundAt36
  have h38 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=37) h37 Thin19.Q10_25_29_boundAt37
  have h39 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=38) h38 Thin19.Q10_25_29_boundAt38
  have h40 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=39) h39 Thin19.Q10_25_29_boundAt39
  have h41 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=40) h40 Thin19.Q10_25_29_boundAt40
  have h42 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=41) h41 Thin19.Q10_25_29_boundAt41
  have h43 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=42) h42 Thin19.Q10_25_29_boundAt42
  have h44 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=43) h43 Thin19.Q10_25_29_boundAt43
  have h45 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=44) h44 Thin19.Q10_25_29_boundAt44
  have h46 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=45) h45 Thin19.Q10_25_29_boundAt45
  have h47 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=46) h46 Thin19.Q10_25_29_boundAt46
  have h48 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=47) h47 Thin19.Q10_25_29_boundAt47
  have h49 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=48) h48 Thin19.Q10_25_29_boundAt48
  have h50 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=49) h49 Thin19.Q10_25_29_boundAt49
  have h51 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=50) h50 Thin19.Q10_25_29_boundAt50
  have h52 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=51) h51 Thin19.Q10_25_29_boundAt51
  have h53 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=52) h52 Thin19.Q10_25_29_boundAt52
  have h54 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=53) h53 Thin19.Q10_25_29_boundAt53
  have h55 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=54) h54 Thin19.Q10_25_29_boundAt54
  have h56 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=55) h55 Thin19.Q10_25_29_boundAt55
  have h57 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=56) h56 Thin19.Q10_25_29_boundAt56
  have h58 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=57) h57 Thin19.Q10_25_29_boundAt57
  have h59 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=58) h58 Thin19.Q10_25_29_boundAt58
  have h60 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=59) h59 Thin19.Q10_25_29_boundAt59
  have h61 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=60) h60 Thin19.Q10_25_29_boundAt60
  have h62 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=61) h61 Thin19.Q10_25_29_boundAt61
  have h63 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=62) h62 Thin19.Q10_25_29_boundAt62
  have h64 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=63) h63 Thin19.Q10_25_29_boundAt63
  have h65 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=64) h64 Thin19.Q10_25_29_boundAt64
  have h66 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=65) h65 Thin19.Q10_25_29_boundAt65
  have h67 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=66) h66 Thin19.Q10_25_29_boundAt66
  have h68 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=67) h67 Thin19.Q10_25_29_boundAt67
  have h69 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=68) h68 Thin19.Q10_25_29_boundAt68
  have h70 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=69) h69 Thin19.Q10_25_29_boundAt69
  have h71 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=70) h70 Thin19.Q10_25_29_boundAt70
  have h72 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=71) h71 Thin19.Q10_25_29_boundAt71
  have h73 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=72) h72 Thin19.Q10_25_29_boundAt72
  have h74 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=73) h73 Thin19.Q10_25_29_boundAt73
  have h75 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=74) h74 Thin19.Q10_25_29_boundAt74
  have h76 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=75) h75 Thin19.Q10_25_29_boundAt75
  have h77 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=76) h76 Thin19.Q10_25_29_boundAt76
  have h78 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=77) h77 Thin19.Q10_25_29_boundAt77
  have h79 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=78) h78 Thin19.Q10_25_29_boundAt78
  have h80 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=79) h79 Thin19.Q10_25_29_boundAt79
  have h81 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=80) h80 Thin19.Q10_25_29_boundAt80
  have h82 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=81) h81 Thin19.Q10_25_29_boundAt81
  have h83 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=82) h82 Thin19.Q10_25_29_boundAt82
  have h84 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=83) h83 Thin19.Q10_25_29_boundAt83
  have h85 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=84) h84 Thin19.Q10_25_29_boundAt84
  have h86 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=85) h85 Thin19.Q10_25_29_boundAt85
  have h87 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=86) h86 Thin19.Q10_25_29_boundAt86
  have h88 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=87) h87 Thin19.Q10_25_29_boundAt87
  have h89 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=88) h88 Thin19.Q10_25_29_boundAt88
  have h90 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=89) h89 Thin19.Q10_25_29_boundAt89
  have h91 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=90) h90 Thin19.Q10_25_29_boundAt90
  have h92 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=91) h91 Thin19.Q10_25_29_boundAt91
  have h93 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=92) h92 Thin19.Q10_25_29_boundAt92
  have h94 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=93) h93 Thin19.Q10_25_29_boundAt93
  have h95 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=94) h94 Thin19.Q10_25_29_boundAt94
  have h96 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=95) h95 Thin19.Q10_25_29_boundAt95
  have h97 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=96) h96 Thin19.Q10_25_29_boundAt96
  have h98 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=97) h97 Thin19.Q10_25_29_boundAt97
  have h99 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=98) h98 Thin19.Q10_25_29_boundAt98
  have h100 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=99) h99 Thin19.Q10_25_29_boundAt99
  have h101 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=100) h100 Thin19.Q10_25_29_boundAt100
  have h102 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=101) h101 Thin19.Q10_25_29_boundAt101
  have h103 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=102) h102 Thin19.Q10_25_29_boundAt102
  have h104 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=103) h103 Thin19.Q10_25_29_boundAt103
  have h105 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=104) h104 Thin19.Q10_25_29_boundAt104
  have h106 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=105) h105 Thin19.Q10_25_29_boundAt105
  have h107 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=106) h106 Thin19.Q10_25_29_boundAt106
  have h108 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=107) h107 Thin19.Q10_25_29_boundAt107
  have h109 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=108) h108 Thin19.Q10_25_29_boundAt108
  have h110 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=109) h109 Thin19.Q10_25_29_boundAt109
  have h111 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=110) h110 Thin19.Q10_25_29_boundAt110
  have h112 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=111) h111 Thin19.Q10_25_29_boundAt111
  have h113 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=112) h112 Thin19.Q10_25_29_boundAt112
  have h114 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=113) h113 Thin19.Q10_25_29_boundAt113
  have h115 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=114) h114 Thin19.Q10_25_29_boundAt114
  have h116 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=115) h115 Thin19.Q10_25_29_boundAt115
  have h117 := check_step (p:=Thin19.Q10_25_29_boundAt) (n:=116) h116 Thin19.Q10_25_29_boundAt116
  exact h117
theorem Q10_25_29_xlab : labelsCheck Q10_25_29.x Q10_25_29_xt1 10 117 = true := by kernel_bool_refl
theorem Q10_25_29_ylab : labelsCheck Q10_25_29.y Q10_25_29_yt1 25 117 = true := by kernel_bool_refl
end RectangularH3.QuotientBinary

namespace RectangularH3.QuotientBinary
namespace Thin19
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

-- The arithmetic shards import only the binary core and one copy of the
-- data; these equalities identify that copy with the wider verifier's data.
private theorem sameD :
    Q10_25_29_red = RectangularH3.QuotientBinary.Q10_25_29_red := rfl
private theorem sameX :
    Q10_25_29_xt1 = RectangularH3.QuotientBinary.Q10_25_29_xt1 := rfl
private theorem sameY :
    Q10_25_29_yt1 = RectangularH3.QuotientBinary.Q10_25_29_yt1 := rfl

private theorem sameRow (D : Reduced) (X Y : FastBinary.Tree) (a b q : Nat) :
    labelsRow D X Y a b q = RectangularH3.QuotientBinary.labelsRow D X Y a b q := rfl

private theorem sameProduct (D : Reduced) (W a b c r q : Nat) :
    labelsProductCheck D W a b c r q =
    RectangularH3.QuotientBinary.labelsProductCheck D W a b c r q := rfl
end Thin19

theorem thin10x25x29Row (q : Nat)
    (h : Thin19.labelsRow Thin19.Q10_25_29_red Thin19.Q10_25_29_xt1
        Thin19.Q10_25_29_yt1 10 25 q = true) :
    labelsRow Q10_25_29_red Q10_25_29_xt1 Q10_25_29_yt1 10 25 q = true := by
  rw [Thin19.sameD, Thin19.sameX, Thin19.sameY, Thin19.sameRow] at h
  exact h

theorem thin10x25x29Product (q : Nat)
    (h : Thin19.labelsProductCheck Thin19.Q10_25_29_red 3857 10 25 29 117 q = true) :
    labelsProductCheck Q10_25_29_red 3857 10 25 29 117 q = true := by
  rw [Thin19.sameD, Thin19.sameProduct] at h
  exact h

#print axioms thin10x25x29Row
#print axioms thin10x25x29Product
end RectangularH3.QuotientBinary

namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem thin10_25_29_rows : ∀ q < 133, labelsRow Q10_25_29_red Q10_25_29_xt1 Q10_25_29_yt1 10 25 q = true := by
  let p : Nat → Bool := labelsRow Q10_25_29_red Q10_25_29_xt1 Q10_25_29_yt1 10 25
  have h0 := check_zero p
  have h1 := check_step (p := p) (n := 0) h0 (thin10x25x29Row 0 Thin19.thin10_25_29_row_0)
  have h2 := check_step (p := p) (n := 1) h1 (thin10x25x29Row 1 Thin19.thin10_25_29_row_1)
  have h3 := check_step (p := p) (n := 2) h2 (thin10x25x29Row 2 Thin19.thin10_25_29_row_2)
  have h4 := check_step (p := p) (n := 3) h3 (thin10x25x29Row 3 Thin19.thin10_25_29_row_3)
  have h5 := check_step (p := p) (n := 4) h4 (thin10x25x29Row 4 Thin19.thin10_25_29_row_4)
  have h6 := check_step (p := p) (n := 5) h5 (thin10x25x29Row 5 Thin19.thin10_25_29_row_5)
  have h7 := check_step (p := p) (n := 6) h6 (thin10x25x29Row 6 Thin19.thin10_25_29_row_6)
  have h8 := check_step (p := p) (n := 7) h7 (thin10x25x29Row 7 Thin19.thin10_25_29_row_7)
  have h9 := check_step (p := p) (n := 8) h8 (thin10x25x29Row 8 Thin19.thin10_25_29_row_8)
  have h10 := check_step (p := p) (n := 9) h9 (thin10x25x29Row 9 Thin19.thin10_25_29_row_9)
  have h11 := check_step (p := p) (n := 10) h10 (thin10x25x29Row 10 Thin19.thin10_25_29_row_10)
  have h12 := check_step (p := p) (n := 11) h11 (thin10x25x29Row 11 Thin19.thin10_25_29_row_11)
  have h13 := check_step (p := p) (n := 12) h12 (thin10x25x29Row 12 Thin19.thin10_25_29_row_12)
  have h14 := check_step (p := p) (n := 13) h13 (thin10x25x29Row 13 Thin19.thin10_25_29_row_13)
  have h15 := check_step (p := p) (n := 14) h14 (thin10x25x29Row 14 Thin19.thin10_25_29_row_14)
  have h16 := check_step (p := p) (n := 15) h15 (thin10x25x29Row 15 Thin19.thin10_25_29_row_15)
  have h17 := check_step (p := p) (n := 16) h16 (thin10x25x29Row 16 Thin19.thin10_25_29_row_16)
  have h18 := check_step (p := p) (n := 17) h17 (thin10x25x29Row 17 Thin19.thin10_25_29_row_17)
  have h19 := check_step (p := p) (n := 18) h18 (thin10x25x29Row 18 Thin19.thin10_25_29_row_18)
  have h20 := check_step (p := p) (n := 19) h19 (thin10x25x29Row 19 Thin19.thin10_25_29_row_19)
  have h21 := check_step (p := p) (n := 20) h20 (thin10x25x29Row 20 Thin19.thin10_25_29_row_20)
  have h22 := check_step (p := p) (n := 21) h21 (thin10x25x29Row 21 Thin19.thin10_25_29_row_21)
  have h23 := check_step (p := p) (n := 22) h22 (thin10x25x29Row 22 Thin19.thin10_25_29_row_22)
  have h24 := check_step (p := p) (n := 23) h23 (thin10x25x29Row 23 Thin19.thin10_25_29_row_23)
  have h25 := check_step (p := p) (n := 24) h24 (thin10x25x29Row 24 Thin19.thin10_25_29_row_24)
  have h26 := check_step (p := p) (n := 25) h25 (thin10x25x29Row 25 Thin19.thin10_25_29_row_25)
  have h27 := check_step (p := p) (n := 26) h26 (thin10x25x29Row 26 Thin19.thin10_25_29_row_26)
  have h28 := check_step (p := p) (n := 27) h27 (thin10x25x29Row 27 Thin19.thin10_25_29_row_27)
  have h29 := check_step (p := p) (n := 28) h28 (thin10x25x29Row 28 Thin19.thin10_25_29_row_28)
  have h30 := check_step (p := p) (n := 29) h29 (thin10x25x29Row 29 Thin19.thin10_25_29_row_29)
  have h31 := check_step (p := p) (n := 30) h30 (thin10x25x29Row 30 Thin19.thin10_25_29_row_30)
  have h32 := check_step (p := p) (n := 31) h31 (thin10x25x29Row 31 Thin19.thin10_25_29_row_31)
  have h33 := check_step (p := p) (n := 32) h32 (thin10x25x29Row 32 Thin19.thin10_25_29_row_32)
  have h34 := check_step (p := p) (n := 33) h33 (thin10x25x29Row 33 Thin19.thin10_25_29_row_33)
  have h35 := check_step (p := p) (n := 34) h34 (thin10x25x29Row 34 Thin19.thin10_25_29_row_34)
  have h36 := check_step (p := p) (n := 35) h35 (thin10x25x29Row 35 Thin19.thin10_25_29_row_35)
  have h37 := check_step (p := p) (n := 36) h36 (thin10x25x29Row 36 Thin19.thin10_25_29_row_36)
  have h38 := check_step (p := p) (n := 37) h37 (thin10x25x29Row 37 Thin19.thin10_25_29_row_37)
  have h39 := check_step (p := p) (n := 38) h38 (thin10x25x29Row 38 Thin19.thin10_25_29_row_38)
  have h40 := check_step (p := p) (n := 39) h39 (thin10x25x29Row 39 Thin19.thin10_25_29_row_39)
  have h41 := check_step (p := p) (n := 40) h40 (thin10x25x29Row 40 Thin19.thin10_25_29_row_40)
  have h42 := check_step (p := p) (n := 41) h41 (thin10x25x29Row 41 Thin19.thin10_25_29_row_41)
  have h43 := check_step (p := p) (n := 42) h42 (thin10x25x29Row 42 Thin19.thin10_25_29_row_42)
  have h44 := check_step (p := p) (n := 43) h43 (thin10x25x29Row 43 Thin19.thin10_25_29_row_43)
  have h45 := check_step (p := p) (n := 44) h44 (thin10x25x29Row 44 Thin19.thin10_25_29_row_44)
  have h46 := check_step (p := p) (n := 45) h45 (thin10x25x29Row 45 Thin19.thin10_25_29_row_45)
  have h47 := check_step (p := p) (n := 46) h46 (thin10x25x29Row 46 Thin19.thin10_25_29_row_46)
  have h48 := check_step (p := p) (n := 47) h47 (thin10x25x29Row 47 Thin19.thin10_25_29_row_47)
  have h49 := check_step (p := p) (n := 48) h48 (thin10x25x29Row 48 Thin19.thin10_25_29_row_48)
  have h50 := check_step (p := p) (n := 49) h49 (thin10x25x29Row 49 Thin19.thin10_25_29_row_49)
  have h51 := check_step (p := p) (n := 50) h50 (thin10x25x29Row 50 Thin19.thin10_25_29_row_50)
  have h52 := check_step (p := p) (n := 51) h51 (thin10x25x29Row 51 Thin19.thin10_25_29_row_51)
  have h53 := check_step (p := p) (n := 52) h52 (thin10x25x29Row 52 Thin19.thin10_25_29_row_52)
  have h54 := check_step (p := p) (n := 53) h53 (thin10x25x29Row 53 Thin19.thin10_25_29_row_53)
  have h55 := check_step (p := p) (n := 54) h54 (thin10x25x29Row 54 Thin19.thin10_25_29_row_54)
  have h56 := check_step (p := p) (n := 55) h55 (thin10x25x29Row 55 Thin19.thin10_25_29_row_55)
  have h57 := check_step (p := p) (n := 56) h56 (thin10x25x29Row 56 Thin19.thin10_25_29_row_56)
  have h58 := check_step (p := p) (n := 57) h57 (thin10x25x29Row 57 Thin19.thin10_25_29_row_57)
  have h59 := check_step (p := p) (n := 58) h58 (thin10x25x29Row 58 Thin19.thin10_25_29_row_58)
  have h60 := check_step (p := p) (n := 59) h59 (thin10x25x29Row 59 Thin19.thin10_25_29_row_59)
  have h61 := check_step (p := p) (n := 60) h60 (thin10x25x29Row 60 Thin19.thin10_25_29_row_60)
  have h62 := check_step (p := p) (n := 61) h61 (thin10x25x29Row 61 Thin19.thin10_25_29_row_61)
  have h63 := check_step (p := p) (n := 62) h62 (thin10x25x29Row 62 Thin19.thin10_25_29_row_62)
  have h64 := check_step (p := p) (n := 63) h63 (thin10x25x29Row 63 Thin19.thin10_25_29_row_63)
  have h65 := check_step (p := p) (n := 64) h64 (thin10x25x29Row 64 Thin19.thin10_25_29_row_64)
  have h66 := check_step (p := p) (n := 65) h65 (thin10x25x29Row 65 Thin19.thin10_25_29_row_65)
  have h67 := check_step (p := p) (n := 66) h66 (thin10x25x29Row 66 Thin19.thin10_25_29_row_66)
  have h68 := check_step (p := p) (n := 67) h67 (thin10x25x29Row 67 Thin19.thin10_25_29_row_67)
  have h69 := check_step (p := p) (n := 68) h68 (thin10x25x29Row 68 Thin19.thin10_25_29_row_68)
  have h70 := check_step (p := p) (n := 69) h69 (thin10x25x29Row 69 Thin19.thin10_25_29_row_69)
  have h71 := check_step (p := p) (n := 70) h70 (thin10x25x29Row 70 Thin19.thin10_25_29_row_70)
  have h72 := check_step (p := p) (n := 71) h71 (thin10x25x29Row 71 Thin19.thin10_25_29_row_71)
  have h73 := check_step (p := p) (n := 72) h72 (thin10x25x29Row 72 Thin19.thin10_25_29_row_72)
  have h74 := check_step (p := p) (n := 73) h73 (thin10x25x29Row 73 Thin19.thin10_25_29_row_73)
  have h75 := check_step (p := p) (n := 74) h74 (thin10x25x29Row 74 Thin19.thin10_25_29_row_74)
  have h76 := check_step (p := p) (n := 75) h75 (thin10x25x29Row 75 Thin19.thin10_25_29_row_75)
  have h77 := check_step (p := p) (n := 76) h76 (thin10x25x29Row 76 Thin19.thin10_25_29_row_76)
  have h78 := check_step (p := p) (n := 77) h77 (thin10x25x29Row 77 Thin19.thin10_25_29_row_77)
  have h79 := check_step (p := p) (n := 78) h78 (thin10x25x29Row 78 Thin19.thin10_25_29_row_78)
  have h80 := check_step (p := p) (n := 79) h79 (thin10x25x29Row 79 Thin19.thin10_25_29_row_79)
  have h81 := check_step (p := p) (n := 80) h80 (thin10x25x29Row 80 Thin19.thin10_25_29_row_80)
  have h82 := check_step (p := p) (n := 81) h81 (thin10x25x29Row 81 Thin19.thin10_25_29_row_81)
  have h83 := check_step (p := p) (n := 82) h82 (thin10x25x29Row 82 Thin19.thin10_25_29_row_82)
  have h84 := check_step (p := p) (n := 83) h83 (thin10x25x29Row 83 Thin19.thin10_25_29_row_83)
  have h85 := check_step (p := p) (n := 84) h84 (thin10x25x29Row 84 Thin19.thin10_25_29_row_84)
  have h86 := check_step (p := p) (n := 85) h85 (thin10x25x29Row 85 Thin19.thin10_25_29_row_85)
  have h87 := check_step (p := p) (n := 86) h86 (thin10x25x29Row 86 Thin19.thin10_25_29_row_86)
  have h88 := check_step (p := p) (n := 87) h87 (thin10x25x29Row 87 Thin19.thin10_25_29_row_87)
  have h89 := check_step (p := p) (n := 88) h88 (thin10x25x29Row 88 Thin19.thin10_25_29_row_88)
  have h90 := check_step (p := p) (n := 89) h89 (thin10x25x29Row 89 Thin19.thin10_25_29_row_89)
  have h91 := check_step (p := p) (n := 90) h90 (thin10x25x29Row 90 Thin19.thin10_25_29_row_90)
  have h92 := check_step (p := p) (n := 91) h91 (thin10x25x29Row 91 Thin19.thin10_25_29_row_91)
  have h93 := check_step (p := p) (n := 92) h92 (thin10x25x29Row 92 Thin19.thin10_25_29_row_92)
  have h94 := check_step (p := p) (n := 93) h93 (thin10x25x29Row 93 Thin19.thin10_25_29_row_93)
  have h95 := check_step (p := p) (n := 94) h94 (thin10x25x29Row 94 Thin19.thin10_25_29_row_94)
  have h96 := check_step (p := p) (n := 95) h95 (thin10x25x29Row 95 Thin19.thin10_25_29_row_95)
  have h97 := check_step (p := p) (n := 96) h96 (thin10x25x29Row 96 Thin19.thin10_25_29_row_96)
  have h98 := check_step (p := p) (n := 97) h97 (thin10x25x29Row 97 Thin19.thin10_25_29_row_97)
  have h99 := check_step (p := p) (n := 98) h98 (thin10x25x29Row 98 Thin19.thin10_25_29_row_98)
  have h100 := check_step (p := p) (n := 99) h99 (thin10x25x29Row 99 Thin19.thin10_25_29_row_99)
  have h101 := check_step (p := p) (n := 100) h100 (thin10x25x29Row 100 Thin19.thin10_25_29_row_100)
  have h102 := check_step (p := p) (n := 101) h101 (thin10x25x29Row 101 Thin19.thin10_25_29_row_101)
  have h103 := check_step (p := p) (n := 102) h102 (thin10x25x29Row 102 Thin19.thin10_25_29_row_102)
  have h104 := check_step (p := p) (n := 103) h103 (thin10x25x29Row 103 Thin19.thin10_25_29_row_103)
  have h105 := check_step (p := p) (n := 104) h104 (thin10x25x29Row 104 Thin19.thin10_25_29_row_104)
  have h106 := check_step (p := p) (n := 105) h105 (thin10x25x29Row 105 Thin19.thin10_25_29_row_105)
  have h107 := check_step (p := p) (n := 106) h106 (thin10x25x29Row 106 Thin19.thin10_25_29_row_106)
  have h108 := check_step (p := p) (n := 107) h107 (thin10x25x29Row 107 Thin19.thin10_25_29_row_107)
  have h109 := check_step (p := p) (n := 108) h108 (thin10x25x29Row 108 Thin19.thin10_25_29_row_108)
  have h110 := check_step (p := p) (n := 109) h109 (thin10x25x29Row 109 Thin19.thin10_25_29_row_109)
  have h111 := check_step (p := p) (n := 110) h110 (thin10x25x29Row 110 Thin19.thin10_25_29_row_110)
  have h112 := check_step (p := p) (n := 111) h111 (thin10x25x29Row 111 Thin19.thin10_25_29_row_111)
  have h113 := check_step (p := p) (n := 112) h112 (thin10x25x29Row 112 Thin19.thin10_25_29_row_112)
  have h114 := check_step (p := p) (n := 113) h113 (thin10x25x29Row 113 Thin19.thin10_25_29_row_113)
  have h115 := check_step (p := p) (n := 114) h114 (thin10x25x29Row 114 Thin19.thin10_25_29_row_114)
  have h116 := check_step (p := p) (n := 115) h115 (thin10x25x29Row 115 Thin19.thin10_25_29_row_115)
  have h117 := check_step (p := p) (n := 116) h116 (thin10x25x29Row 116 Thin19.thin10_25_29_row_116)
  have h118 := check_step (p := p) (n := 117) h117 (thin10x25x29Row 117 Thin19.thin10_25_29_row_117)
  have h119 := check_step (p := p) (n := 118) h118 (thin10x25x29Row 118 Thin19.thin10_25_29_row_118)
  have h120 := check_step (p := p) (n := 119) h119 (thin10x25x29Row 119 Thin19.thin10_25_29_row_119)
  have h121 := check_step (p := p) (n := 120) h120 (thin10x25x29Row 120 Thin19.thin10_25_29_row_120)
  have h122 := check_step (p := p) (n := 121) h121 (thin10x25x29Row 121 Thin19.thin10_25_29_row_121)
  have h123 := check_step (p := p) (n := 122) h122 (thin10x25x29Row 122 Thin19.thin10_25_29_row_122)
  have h124 := check_step (p := p) (n := 123) h123 (thin10x25x29Row 123 Thin19.thin10_25_29_row_123)
  have h125 := check_step (p := p) (n := 124) h124 (thin10x25x29Row 124 Thin19.thin10_25_29_row_124)
  have h126 := check_step (p := p) (n := 125) h125 (thin10x25x29Row 125 Thin19.thin10_25_29_row_125)
  have h127 := check_step (p := p) (n := 126) h126 (thin10x25x29Row 126 Thin19.thin10_25_29_row_126)
  have h128 := check_step (p := p) (n := 127) h127 (thin10x25x29Row 127 Thin19.thin10_25_29_row_127)
  have h129 := check_step (p := p) (n := 128) h128 (thin10x25x29Row 128 Thin19.thin10_25_29_row_128)
  have h130 := check_step (p := p) (n := 129) h129 (thin10x25x29Row 129 Thin19.thin10_25_29_row_129)
  have h131 := check_step (p := p) (n := 130) h130 (thin10x25x29Row 130 Thin19.thin10_25_29_row_130)
  have h132 := check_step (p := p) (n := 131) h131 (thin10x25x29Row 131 Thin19.thin10_25_29_row_131)
  have h133 := check_step (p := p) (n := 132) h132 (thin10x25x29Row 132 Thin19.thin10_25_29_row_132)
  exact h133
theorem thin10_25_29_prods : ∀ q < 133, labelsProductCheck Q10_25_29_red 3857 10 25 29 117 q = true := by
  let p : Nat → Bool := labelsProductCheck Q10_25_29_red 3857 10 25 29 117
  have h0 := check_zero p
  have h1 := check_step (p := p) (n := 0) h0 (thin10x25x29Product 0 Thin19.thin10_25_29_prod_0)
  have h2 := check_step (p := p) (n := 1) h1 (thin10x25x29Product 1 Thin19.thin10_25_29_prod_1)
  have h3 := check_step (p := p) (n := 2) h2 (thin10x25x29Product 2 Thin19.thin10_25_29_prod_2)
  have h4 := check_step (p := p) (n := 3) h3 (thin10x25x29Product 3 Thin19.thin10_25_29_prod_3)
  have h5 := check_step (p := p) (n := 4) h4 (thin10x25x29Product 4 Thin19.thin10_25_29_prod_4)
  have h6 := check_step (p := p) (n := 5) h5 (thin10x25x29Product 5 Thin19.thin10_25_29_prod_5)
  have h7 := check_step (p := p) (n := 6) h6 (thin10x25x29Product 6 Thin19.thin10_25_29_prod_6)
  have h8 := check_step (p := p) (n := 7) h7 (thin10x25x29Product 7 Thin19.thin10_25_29_prod_7)
  have h9 := check_step (p := p) (n := 8) h8 (thin10x25x29Product 8 Thin19.thin10_25_29_prod_8)
  have h10 := check_step (p := p) (n := 9) h9 (thin10x25x29Product 9 Thin19.thin10_25_29_prod_9)
  have h11 := check_step (p := p) (n := 10) h10 (thin10x25x29Product 10 Thin19.thin10_25_29_prod_10)
  have h12 := check_step (p := p) (n := 11) h11 (thin10x25x29Product 11 Thin19.thin10_25_29_prod_11)
  have h13 := check_step (p := p) (n := 12) h12 (thin10x25x29Product 12 Thin19.thin10_25_29_prod_12)
  have h14 := check_step (p := p) (n := 13) h13 (thin10x25x29Product 13 Thin19.thin10_25_29_prod_13)
  have h15 := check_step (p := p) (n := 14) h14 (thin10x25x29Product 14 Thin19.thin10_25_29_prod_14)
  have h16 := check_step (p := p) (n := 15) h15 (thin10x25x29Product 15 Thin19.thin10_25_29_prod_15)
  have h17 := check_step (p := p) (n := 16) h16 (thin10x25x29Product 16 Thin19.thin10_25_29_prod_16)
  have h18 := check_step (p := p) (n := 17) h17 (thin10x25x29Product 17 Thin19.thin10_25_29_prod_17)
  have h19 := check_step (p := p) (n := 18) h18 (thin10x25x29Product 18 Thin19.thin10_25_29_prod_18)
  have h20 := check_step (p := p) (n := 19) h19 (thin10x25x29Product 19 Thin19.thin10_25_29_prod_19)
  have h21 := check_step (p := p) (n := 20) h20 (thin10x25x29Product 20 Thin19.thin10_25_29_prod_20)
  have h22 := check_step (p := p) (n := 21) h21 (thin10x25x29Product 21 Thin19.thin10_25_29_prod_21)
  have h23 := check_step (p := p) (n := 22) h22 (thin10x25x29Product 22 Thin19.thin10_25_29_prod_22)
  have h24 := check_step (p := p) (n := 23) h23 (thin10x25x29Product 23 Thin19.thin10_25_29_prod_23)
  have h25 := check_step (p := p) (n := 24) h24 (thin10x25x29Product 24 Thin19.thin10_25_29_prod_24)
  have h26 := check_step (p := p) (n := 25) h25 (thin10x25x29Product 25 Thin19.thin10_25_29_prod_25)
  have h27 := check_step (p := p) (n := 26) h26 (thin10x25x29Product 26 Thin19.thin10_25_29_prod_26)
  have h28 := check_step (p := p) (n := 27) h27 (thin10x25x29Product 27 Thin19.thin10_25_29_prod_27)
  have h29 := check_step (p := p) (n := 28) h28 (thin10x25x29Product 28 Thin19.thin10_25_29_prod_28)
  have h30 := check_step (p := p) (n := 29) h29 (thin10x25x29Product 29 Thin19.thin10_25_29_prod_29)
  have h31 := check_step (p := p) (n := 30) h30 (thin10x25x29Product 30 Thin19.thin10_25_29_prod_30)
  have h32 := check_step (p := p) (n := 31) h31 (thin10x25x29Product 31 Thin19.thin10_25_29_prod_31)
  have h33 := check_step (p := p) (n := 32) h32 (thin10x25x29Product 32 Thin19.thin10_25_29_prod_32)
  have h34 := check_step (p := p) (n := 33) h33 (thin10x25x29Product 33 Thin19.thin10_25_29_prod_33)
  have h35 := check_step (p := p) (n := 34) h34 (thin10x25x29Product 34 Thin19.thin10_25_29_prod_34)
  have h36 := check_step (p := p) (n := 35) h35 (thin10x25x29Product 35 Thin19.thin10_25_29_prod_35)
  have h37 := check_step (p := p) (n := 36) h36 (thin10x25x29Product 36 Thin19.thin10_25_29_prod_36)
  have h38 := check_step (p := p) (n := 37) h37 (thin10x25x29Product 37 Thin19.thin10_25_29_prod_37)
  have h39 := check_step (p := p) (n := 38) h38 (thin10x25x29Product 38 Thin19.thin10_25_29_prod_38)
  have h40 := check_step (p := p) (n := 39) h39 (thin10x25x29Product 39 Thin19.thin10_25_29_prod_39)
  have h41 := check_step (p := p) (n := 40) h40 (thin10x25x29Product 40 Thin19.thin10_25_29_prod_40)
  have h42 := check_step (p := p) (n := 41) h41 (thin10x25x29Product 41 Thin19.thin10_25_29_prod_41)
  have h43 := check_step (p := p) (n := 42) h42 (thin10x25x29Product 42 Thin19.thin10_25_29_prod_42)
  have h44 := check_step (p := p) (n := 43) h43 (thin10x25x29Product 43 Thin19.thin10_25_29_prod_43)
  have h45 := check_step (p := p) (n := 44) h44 (thin10x25x29Product 44 Thin19.thin10_25_29_prod_44)
  have h46 := check_step (p := p) (n := 45) h45 (thin10x25x29Product 45 Thin19.thin10_25_29_prod_45)
  have h47 := check_step (p := p) (n := 46) h46 (thin10x25x29Product 46 Thin19.thin10_25_29_prod_46)
  have h48 := check_step (p := p) (n := 47) h47 (thin10x25x29Product 47 Thin19.thin10_25_29_prod_47)
  have h49 := check_step (p := p) (n := 48) h48 (thin10x25x29Product 48 Thin19.thin10_25_29_prod_48)
  have h50 := check_step (p := p) (n := 49) h49 (thin10x25x29Product 49 Thin19.thin10_25_29_prod_49)
  have h51 := check_step (p := p) (n := 50) h50 (thin10x25x29Product 50 Thin19.thin10_25_29_prod_50)
  have h52 := check_step (p := p) (n := 51) h51 (thin10x25x29Product 51 Thin19.thin10_25_29_prod_51)
  have h53 := check_step (p := p) (n := 52) h52 (thin10x25x29Product 52 Thin19.thin10_25_29_prod_52)
  have h54 := check_step (p := p) (n := 53) h53 (thin10x25x29Product 53 Thin19.thin10_25_29_prod_53)
  have h55 := check_step (p := p) (n := 54) h54 (thin10x25x29Product 54 Thin19.thin10_25_29_prod_54)
  have h56 := check_step (p := p) (n := 55) h55 (thin10x25x29Product 55 Thin19.thin10_25_29_prod_55)
  have h57 := check_step (p := p) (n := 56) h56 (thin10x25x29Product 56 Thin19.thin10_25_29_prod_56)
  have h58 := check_step (p := p) (n := 57) h57 (thin10x25x29Product 57 Thin19.thin10_25_29_prod_57)
  have h59 := check_step (p := p) (n := 58) h58 (thin10x25x29Product 58 Thin19.thin10_25_29_prod_58)
  have h60 := check_step (p := p) (n := 59) h59 (thin10x25x29Product 59 Thin19.thin10_25_29_prod_59)
  have h61 := check_step (p := p) (n := 60) h60 (thin10x25x29Product 60 Thin19.thin10_25_29_prod_60)
  have h62 := check_step (p := p) (n := 61) h61 (thin10x25x29Product 61 Thin19.thin10_25_29_prod_61)
  have h63 := check_step (p := p) (n := 62) h62 (thin10x25x29Product 62 Thin19.thin10_25_29_prod_62)
  have h64 := check_step (p := p) (n := 63) h63 (thin10x25x29Product 63 Thin19.thin10_25_29_prod_63)
  have h65 := check_step (p := p) (n := 64) h64 (thin10x25x29Product 64 Thin19.thin10_25_29_prod_64)
  have h66 := check_step (p := p) (n := 65) h65 (thin10x25x29Product 65 Thin19.thin10_25_29_prod_65)
  have h67 := check_step (p := p) (n := 66) h66 (thin10x25x29Product 66 Thin19.thin10_25_29_prod_66)
  have h68 := check_step (p := p) (n := 67) h67 (thin10x25x29Product 67 Thin19.thin10_25_29_prod_67)
  have h69 := check_step (p := p) (n := 68) h68 (thin10x25x29Product 68 Thin19.thin10_25_29_prod_68)
  have h70 := check_step (p := p) (n := 69) h69 (thin10x25x29Product 69 Thin19.thin10_25_29_prod_69)
  have h71 := check_step (p := p) (n := 70) h70 (thin10x25x29Product 70 Thin19.thin10_25_29_prod_70)
  have h72 := check_step (p := p) (n := 71) h71 (thin10x25x29Product 71 Thin19.thin10_25_29_prod_71)
  have h73 := check_step (p := p) (n := 72) h72 (thin10x25x29Product 72 Thin19.thin10_25_29_prod_72)
  have h74 := check_step (p := p) (n := 73) h73 (thin10x25x29Product 73 Thin19.thin10_25_29_prod_73)
  have h75 := check_step (p := p) (n := 74) h74 (thin10x25x29Product 74 Thin19.thin10_25_29_prod_74)
  have h76 := check_step (p := p) (n := 75) h75 (thin10x25x29Product 75 Thin19.thin10_25_29_prod_75)
  have h77 := check_step (p := p) (n := 76) h76 (thin10x25x29Product 76 Thin19.thin10_25_29_prod_76)
  have h78 := check_step (p := p) (n := 77) h77 (thin10x25x29Product 77 Thin19.thin10_25_29_prod_77)
  have h79 := check_step (p := p) (n := 78) h78 (thin10x25x29Product 78 Thin19.thin10_25_29_prod_78)
  have h80 := check_step (p := p) (n := 79) h79 (thin10x25x29Product 79 Thin19.thin10_25_29_prod_79)
  have h81 := check_step (p := p) (n := 80) h80 (thin10x25x29Product 80 Thin19.thin10_25_29_prod_80)
  have h82 := check_step (p := p) (n := 81) h81 (thin10x25x29Product 81 Thin19.thin10_25_29_prod_81)
  have h83 := check_step (p := p) (n := 82) h82 (thin10x25x29Product 82 Thin19.thin10_25_29_prod_82)
  have h84 := check_step (p := p) (n := 83) h83 (thin10x25x29Product 83 Thin19.thin10_25_29_prod_83)
  have h85 := check_step (p := p) (n := 84) h84 (thin10x25x29Product 84 Thin19.thin10_25_29_prod_84)
  have h86 := check_step (p := p) (n := 85) h85 (thin10x25x29Product 85 Thin19.thin10_25_29_prod_85)
  have h87 := check_step (p := p) (n := 86) h86 (thin10x25x29Product 86 Thin19.thin10_25_29_prod_86)
  have h88 := check_step (p := p) (n := 87) h87 (thin10x25x29Product 87 Thin19.thin10_25_29_prod_87)
  have h89 := check_step (p := p) (n := 88) h88 (thin10x25x29Product 88 Thin19.thin10_25_29_prod_88)
  have h90 := check_step (p := p) (n := 89) h89 (thin10x25x29Product 89 Thin19.thin10_25_29_prod_89)
  have h91 := check_step (p := p) (n := 90) h90 (thin10x25x29Product 90 Thin19.thin10_25_29_prod_90)
  have h92 := check_step (p := p) (n := 91) h91 (thin10x25x29Product 91 Thin19.thin10_25_29_prod_91)
  have h93 := check_step (p := p) (n := 92) h92 (thin10x25x29Product 92 Thin19.thin10_25_29_prod_92)
  have h94 := check_step (p := p) (n := 93) h93 (thin10x25x29Product 93 Thin19.thin10_25_29_prod_93)
  have h95 := check_step (p := p) (n := 94) h94 (thin10x25x29Product 94 Thin19.thin10_25_29_prod_94)
  have h96 := check_step (p := p) (n := 95) h95 (thin10x25x29Product 95 Thin19.thin10_25_29_prod_95)
  have h97 := check_step (p := p) (n := 96) h96 (thin10x25x29Product 96 Thin19.thin10_25_29_prod_96)
  have h98 := check_step (p := p) (n := 97) h97 (thin10x25x29Product 97 Thin19.thin10_25_29_prod_97)
  have h99 := check_step (p := p) (n := 98) h98 (thin10x25x29Product 98 Thin19.thin10_25_29_prod_98)
  have h100 := check_step (p := p) (n := 99) h99 (thin10x25x29Product 99 Thin19.thin10_25_29_prod_99)
  have h101 := check_step (p := p) (n := 100) h100 (thin10x25x29Product 100 Thin19.thin10_25_29_prod_100)
  have h102 := check_step (p := p) (n := 101) h101 (thin10x25x29Product 101 Thin19.thin10_25_29_prod_101)
  have h103 := check_step (p := p) (n := 102) h102 (thin10x25x29Product 102 Thin19.thin10_25_29_prod_102)
  have h104 := check_step (p := p) (n := 103) h103 (thin10x25x29Product 103 Thin19.thin10_25_29_prod_103)
  have h105 := check_step (p := p) (n := 104) h104 (thin10x25x29Product 104 Thin19.thin10_25_29_prod_104)
  have h106 := check_step (p := p) (n := 105) h105 (thin10x25x29Product 105 Thin19.thin10_25_29_prod_105)
  have h107 := check_step (p := p) (n := 106) h106 (thin10x25x29Product 106 Thin19.thin10_25_29_prod_106)
  have h108 := check_step (p := p) (n := 107) h107 (thin10x25x29Product 107 Thin19.thin10_25_29_prod_107)
  have h109 := check_step (p := p) (n := 108) h108 (thin10x25x29Product 108 Thin19.thin10_25_29_prod_108)
  have h110 := check_step (p := p) (n := 109) h109 (thin10x25x29Product 109 Thin19.thin10_25_29_prod_109)
  have h111 := check_step (p := p) (n := 110) h110 (thin10x25x29Product 110 Thin19.thin10_25_29_prod_110)
  have h112 := check_step (p := p) (n := 111) h111 (thin10x25x29Product 111 Thin19.thin10_25_29_prod_111)
  have h113 := check_step (p := p) (n := 112) h112 (thin10x25x29Product 112 Thin19.thin10_25_29_prod_112)
  have h114 := check_step (p := p) (n := 113) h113 (thin10x25x29Product 113 Thin19.thin10_25_29_prod_113)
  have h115 := check_step (p := p) (n := 114) h114 (thin10x25x29Product 114 Thin19.thin10_25_29_prod_114)
  have h116 := check_step (p := p) (n := 115) h115 (thin10x25x29Product 115 Thin19.thin10_25_29_prod_115)
  have h117 := check_step (p := p) (n := 116) h116 (thin10x25x29Product 116 Thin19.thin10_25_29_prod_116)
  have h118 := check_step (p := p) (n := 117) h117 (thin10x25x29Product 117 Thin19.thin10_25_29_prod_117)
  have h119 := check_step (p := p) (n := 118) h118 (thin10x25x29Product 118 Thin19.thin10_25_29_prod_118)
  have h120 := check_step (p := p) (n := 119) h119 (thin10x25x29Product 119 Thin19.thin10_25_29_prod_119)
  have h121 := check_step (p := p) (n := 120) h120 (thin10x25x29Product 120 Thin19.thin10_25_29_prod_120)
  have h122 := check_step (p := p) (n := 121) h121 (thin10x25x29Product 121 Thin19.thin10_25_29_prod_121)
  have h123 := check_step (p := p) (n := 122) h122 (thin10x25x29Product 122 Thin19.thin10_25_29_prod_122)
  have h124 := check_step (p := p) (n := 123) h123 (thin10x25x29Product 123 Thin19.thin10_25_29_prod_123)
  have h125 := check_step (p := p) (n := 124) h124 (thin10x25x29Product 124 Thin19.thin10_25_29_prod_124)
  have h126 := check_step (p := p) (n := 125) h125 (thin10x25x29Product 125 Thin19.thin10_25_29_prod_125)
  have h127 := check_step (p := p) (n := 126) h126 (thin10x25x29Product 126 Thin19.thin10_25_29_prod_126)
  have h128 := check_step (p := p) (n := 127) h127 (thin10x25x29Product 127 Thin19.thin10_25_29_prod_127)
  have h129 := check_step (p := p) (n := 128) h128 (thin10x25x29Product 128 Thin19.thin10_25_29_prod_128)
  have h130 := check_step (p := p) (n := 129) h129 (thin10x25x29Product 129 Thin19.thin10_25_29_prod_129)
  have h131 := check_step (p := p) (n := 130) h130 (thin10x25x29Product 130 Thin19.thin10_25_29_prod_130)
  have h132 := check_step (p := p) (n := 131) h131 (thin10x25x29Product 131 Thin19.thin10_25_29_prod_131)
  have h133 := check_step (p := p) (n := 132) h132 (thin10x25x29Product 132 Thin19.thin10_25_29_prod_132)
  exact h133
theorem seed_10_25_29 : GridSpan 10 25 29 117 :=
  labels_grid (D:=Q10_25_29_red) (X:=Q10_25_29_xt1) (Y:=Q10_25_29_yt1) (a:=10) (b:=25) (c:=29) (e:=133) (r:=117)
    (by decide) Q10_25_29_old Q10_25_29_xlab Q10_25_29_ylab thin10_25_29_rows Q10_25_29_ub thin10_25_29_prods

#print axioms seed_10_25_29
end RectangularH3.QuotientBinary
