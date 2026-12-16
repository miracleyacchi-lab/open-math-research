import SeedThin10_29_35Old0
import SeedThin10_29_35Old2
import SeedThin10_29_35Old4
import SeedThin10_29_35Old6
import SeedThin10_29_35Old8
import SeedThin10_29_35Bound0
import SeedThin10_29_35Bound28
import SeedThin10_29_35Bound56
import SeedThin10_29_35Bound84
import SeedThin10_29_35Bound112
import SeedThin10_29_35Bound140
import PackedLabelsGrid
import CachedReduced
namespace RectangularH3.QuotientBinary
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
abbrev Q10_29_35 : Data := Thin19.Q10_29_35
abbrev Q10_29_35_red : Reduced := Thin19.Q10_29_35_red
abbrev Q10_29_35_xt1 : FastBinary.Tree := Thin19.Q10_29_35_xt1
abbrev Q10_29_35_yt1 : FastBinary.Tree := Thin19.Q10_29_35_yt1
theorem Q10_29_35_old : checkOld Q10_29_35 10 29 149 141 = true := by
  apply FastBinary.checkRange_complete
  change ∀ i < 10, Thin19.thinOldAt i = true
  have h0 := check_zero Thin19.thinOldAt
  have h1 := check_step (p:=Thin19.thinOldAt) (n:=0) h0 Thin19.thinOldAt0
  have h2 := check_step (p:=Thin19.thinOldAt) (n:=1) h1 Thin19.thinOldAt1
  have h3 := check_step (p:=Thin19.thinOldAt) (n:=2) h2 Thin19.thinOldAt2
  have h4 := check_step (p:=Thin19.thinOldAt) (n:=3) h3 Thin19.thinOldAt3
  have h5 := check_step (p:=Thin19.thinOldAt) (n:=4) h4 Thin19.thinOldAt4
  have h6 := check_step (p:=Thin19.thinOldAt) (n:=5) h5 Thin19.thinOldAt5
  have h7 := check_step (p:=Thin19.thinOldAt) (n:=6) h6 Thin19.thinOldAt6
  have h8 := check_step (p:=Thin19.thinOldAt) (n:=7) h7 Thin19.thinOldAt7
  have h9 := check_step (p:=Thin19.thinOldAt) (n:=8) h8 Thin19.thinOldAt8
  have h10 := check_step (p:=Thin19.thinOldAt) (n:=9) h9 Thin19.thinOldAt9
  exact h10
theorem Q10_29_35_ub : checksBounds Q10_29_35 5215 10 29 141 = true := by
  apply FastBinary.checkRange_complete
  change ∀ i < 141, Thin19.thinBoundAt i = true
  have h0 := check_zero Thin19.thinBoundAt
  have h1 := check_step (p:=Thin19.thinBoundAt) (n:=0) h0 Thin19.thinBoundAt0
  have h2 := check_step (p:=Thin19.thinBoundAt) (n:=1) h1 Thin19.thinBoundAt1
  have h3 := check_step (p:=Thin19.thinBoundAt) (n:=2) h2 Thin19.thinBoundAt2
  have h4 := check_step (p:=Thin19.thinBoundAt) (n:=3) h3 Thin19.thinBoundAt3
  have h5 := check_step (p:=Thin19.thinBoundAt) (n:=4) h4 Thin19.thinBoundAt4
  have h6 := check_step (p:=Thin19.thinBoundAt) (n:=5) h5 Thin19.thinBoundAt5
  have h7 := check_step (p:=Thin19.thinBoundAt) (n:=6) h6 Thin19.thinBoundAt6
  have h8 := check_step (p:=Thin19.thinBoundAt) (n:=7) h7 Thin19.thinBoundAt7
  have h9 := check_step (p:=Thin19.thinBoundAt) (n:=8) h8 Thin19.thinBoundAt8
  have h10 := check_step (p:=Thin19.thinBoundAt) (n:=9) h9 Thin19.thinBoundAt9
  have h11 := check_step (p:=Thin19.thinBoundAt) (n:=10) h10 Thin19.thinBoundAt10
  have h12 := check_step (p:=Thin19.thinBoundAt) (n:=11) h11 Thin19.thinBoundAt11
  have h13 := check_step (p:=Thin19.thinBoundAt) (n:=12) h12 Thin19.thinBoundAt12
  have h14 := check_step (p:=Thin19.thinBoundAt) (n:=13) h13 Thin19.thinBoundAt13
  have h15 := check_step (p:=Thin19.thinBoundAt) (n:=14) h14 Thin19.thinBoundAt14
  have h16 := check_step (p:=Thin19.thinBoundAt) (n:=15) h15 Thin19.thinBoundAt15
  have h17 := check_step (p:=Thin19.thinBoundAt) (n:=16) h16 Thin19.thinBoundAt16
  have h18 := check_step (p:=Thin19.thinBoundAt) (n:=17) h17 Thin19.thinBoundAt17
  have h19 := check_step (p:=Thin19.thinBoundAt) (n:=18) h18 Thin19.thinBoundAt18
  have h20 := check_step (p:=Thin19.thinBoundAt) (n:=19) h19 Thin19.thinBoundAt19
  have h21 := check_step (p:=Thin19.thinBoundAt) (n:=20) h20 Thin19.thinBoundAt20
  have h22 := check_step (p:=Thin19.thinBoundAt) (n:=21) h21 Thin19.thinBoundAt21
  have h23 := check_step (p:=Thin19.thinBoundAt) (n:=22) h22 Thin19.thinBoundAt22
  have h24 := check_step (p:=Thin19.thinBoundAt) (n:=23) h23 Thin19.thinBoundAt23
  have h25 := check_step (p:=Thin19.thinBoundAt) (n:=24) h24 Thin19.thinBoundAt24
  have h26 := check_step (p:=Thin19.thinBoundAt) (n:=25) h25 Thin19.thinBoundAt25
  have h27 := check_step (p:=Thin19.thinBoundAt) (n:=26) h26 Thin19.thinBoundAt26
  have h28 := check_step (p:=Thin19.thinBoundAt) (n:=27) h27 Thin19.thinBoundAt27
  have h29 := check_step (p:=Thin19.thinBoundAt) (n:=28) h28 Thin19.thinBoundAt28
  have h30 := check_step (p:=Thin19.thinBoundAt) (n:=29) h29 Thin19.thinBoundAt29
  have h31 := check_step (p:=Thin19.thinBoundAt) (n:=30) h30 Thin19.thinBoundAt30
  have h32 := check_step (p:=Thin19.thinBoundAt) (n:=31) h31 Thin19.thinBoundAt31
  have h33 := check_step (p:=Thin19.thinBoundAt) (n:=32) h32 Thin19.thinBoundAt32
  have h34 := check_step (p:=Thin19.thinBoundAt) (n:=33) h33 Thin19.thinBoundAt33
  have h35 := check_step (p:=Thin19.thinBoundAt) (n:=34) h34 Thin19.thinBoundAt34
  have h36 := check_step (p:=Thin19.thinBoundAt) (n:=35) h35 Thin19.thinBoundAt35
  have h37 := check_step (p:=Thin19.thinBoundAt) (n:=36) h36 Thin19.thinBoundAt36
  have h38 := check_step (p:=Thin19.thinBoundAt) (n:=37) h37 Thin19.thinBoundAt37
  have h39 := check_step (p:=Thin19.thinBoundAt) (n:=38) h38 Thin19.thinBoundAt38
  have h40 := check_step (p:=Thin19.thinBoundAt) (n:=39) h39 Thin19.thinBoundAt39
  have h41 := check_step (p:=Thin19.thinBoundAt) (n:=40) h40 Thin19.thinBoundAt40
  have h42 := check_step (p:=Thin19.thinBoundAt) (n:=41) h41 Thin19.thinBoundAt41
  have h43 := check_step (p:=Thin19.thinBoundAt) (n:=42) h42 Thin19.thinBoundAt42
  have h44 := check_step (p:=Thin19.thinBoundAt) (n:=43) h43 Thin19.thinBoundAt43
  have h45 := check_step (p:=Thin19.thinBoundAt) (n:=44) h44 Thin19.thinBoundAt44
  have h46 := check_step (p:=Thin19.thinBoundAt) (n:=45) h45 Thin19.thinBoundAt45
  have h47 := check_step (p:=Thin19.thinBoundAt) (n:=46) h46 Thin19.thinBoundAt46
  have h48 := check_step (p:=Thin19.thinBoundAt) (n:=47) h47 Thin19.thinBoundAt47
  have h49 := check_step (p:=Thin19.thinBoundAt) (n:=48) h48 Thin19.thinBoundAt48
  have h50 := check_step (p:=Thin19.thinBoundAt) (n:=49) h49 Thin19.thinBoundAt49
  have h51 := check_step (p:=Thin19.thinBoundAt) (n:=50) h50 Thin19.thinBoundAt50
  have h52 := check_step (p:=Thin19.thinBoundAt) (n:=51) h51 Thin19.thinBoundAt51
  have h53 := check_step (p:=Thin19.thinBoundAt) (n:=52) h52 Thin19.thinBoundAt52
  have h54 := check_step (p:=Thin19.thinBoundAt) (n:=53) h53 Thin19.thinBoundAt53
  have h55 := check_step (p:=Thin19.thinBoundAt) (n:=54) h54 Thin19.thinBoundAt54
  have h56 := check_step (p:=Thin19.thinBoundAt) (n:=55) h55 Thin19.thinBoundAt55
  have h57 := check_step (p:=Thin19.thinBoundAt) (n:=56) h56 Thin19.thinBoundAt56
  have h58 := check_step (p:=Thin19.thinBoundAt) (n:=57) h57 Thin19.thinBoundAt57
  have h59 := check_step (p:=Thin19.thinBoundAt) (n:=58) h58 Thin19.thinBoundAt58
  have h60 := check_step (p:=Thin19.thinBoundAt) (n:=59) h59 Thin19.thinBoundAt59
  have h61 := check_step (p:=Thin19.thinBoundAt) (n:=60) h60 Thin19.thinBoundAt60
  have h62 := check_step (p:=Thin19.thinBoundAt) (n:=61) h61 Thin19.thinBoundAt61
  have h63 := check_step (p:=Thin19.thinBoundAt) (n:=62) h62 Thin19.thinBoundAt62
  have h64 := check_step (p:=Thin19.thinBoundAt) (n:=63) h63 Thin19.thinBoundAt63
  have h65 := check_step (p:=Thin19.thinBoundAt) (n:=64) h64 Thin19.thinBoundAt64
  have h66 := check_step (p:=Thin19.thinBoundAt) (n:=65) h65 Thin19.thinBoundAt65
  have h67 := check_step (p:=Thin19.thinBoundAt) (n:=66) h66 Thin19.thinBoundAt66
  have h68 := check_step (p:=Thin19.thinBoundAt) (n:=67) h67 Thin19.thinBoundAt67
  have h69 := check_step (p:=Thin19.thinBoundAt) (n:=68) h68 Thin19.thinBoundAt68
  have h70 := check_step (p:=Thin19.thinBoundAt) (n:=69) h69 Thin19.thinBoundAt69
  have h71 := check_step (p:=Thin19.thinBoundAt) (n:=70) h70 Thin19.thinBoundAt70
  have h72 := check_step (p:=Thin19.thinBoundAt) (n:=71) h71 Thin19.thinBoundAt71
  have h73 := check_step (p:=Thin19.thinBoundAt) (n:=72) h72 Thin19.thinBoundAt72
  have h74 := check_step (p:=Thin19.thinBoundAt) (n:=73) h73 Thin19.thinBoundAt73
  have h75 := check_step (p:=Thin19.thinBoundAt) (n:=74) h74 Thin19.thinBoundAt74
  have h76 := check_step (p:=Thin19.thinBoundAt) (n:=75) h75 Thin19.thinBoundAt75
  have h77 := check_step (p:=Thin19.thinBoundAt) (n:=76) h76 Thin19.thinBoundAt76
  have h78 := check_step (p:=Thin19.thinBoundAt) (n:=77) h77 Thin19.thinBoundAt77
  have h79 := check_step (p:=Thin19.thinBoundAt) (n:=78) h78 Thin19.thinBoundAt78
  have h80 := check_step (p:=Thin19.thinBoundAt) (n:=79) h79 Thin19.thinBoundAt79
  have h81 := check_step (p:=Thin19.thinBoundAt) (n:=80) h80 Thin19.thinBoundAt80
  have h82 := check_step (p:=Thin19.thinBoundAt) (n:=81) h81 Thin19.thinBoundAt81
  have h83 := check_step (p:=Thin19.thinBoundAt) (n:=82) h82 Thin19.thinBoundAt82
  have h84 := check_step (p:=Thin19.thinBoundAt) (n:=83) h83 Thin19.thinBoundAt83
  have h85 := check_step (p:=Thin19.thinBoundAt) (n:=84) h84 Thin19.thinBoundAt84
  have h86 := check_step (p:=Thin19.thinBoundAt) (n:=85) h85 Thin19.thinBoundAt85
  have h87 := check_step (p:=Thin19.thinBoundAt) (n:=86) h86 Thin19.thinBoundAt86
  have h88 := check_step (p:=Thin19.thinBoundAt) (n:=87) h87 Thin19.thinBoundAt87
  have h89 := check_step (p:=Thin19.thinBoundAt) (n:=88) h88 Thin19.thinBoundAt88
  have h90 := check_step (p:=Thin19.thinBoundAt) (n:=89) h89 Thin19.thinBoundAt89
  have h91 := check_step (p:=Thin19.thinBoundAt) (n:=90) h90 Thin19.thinBoundAt90
  have h92 := check_step (p:=Thin19.thinBoundAt) (n:=91) h91 Thin19.thinBoundAt91
  have h93 := check_step (p:=Thin19.thinBoundAt) (n:=92) h92 Thin19.thinBoundAt92
  have h94 := check_step (p:=Thin19.thinBoundAt) (n:=93) h93 Thin19.thinBoundAt93
  have h95 := check_step (p:=Thin19.thinBoundAt) (n:=94) h94 Thin19.thinBoundAt94
  have h96 := check_step (p:=Thin19.thinBoundAt) (n:=95) h95 Thin19.thinBoundAt95
  have h97 := check_step (p:=Thin19.thinBoundAt) (n:=96) h96 Thin19.thinBoundAt96
  have h98 := check_step (p:=Thin19.thinBoundAt) (n:=97) h97 Thin19.thinBoundAt97
  have h99 := check_step (p:=Thin19.thinBoundAt) (n:=98) h98 Thin19.thinBoundAt98
  have h100 := check_step (p:=Thin19.thinBoundAt) (n:=99) h99 Thin19.thinBoundAt99
  have h101 := check_step (p:=Thin19.thinBoundAt) (n:=100) h100 Thin19.thinBoundAt100
  have h102 := check_step (p:=Thin19.thinBoundAt) (n:=101) h101 Thin19.thinBoundAt101
  have h103 := check_step (p:=Thin19.thinBoundAt) (n:=102) h102 Thin19.thinBoundAt102
  have h104 := check_step (p:=Thin19.thinBoundAt) (n:=103) h103 Thin19.thinBoundAt103
  have h105 := check_step (p:=Thin19.thinBoundAt) (n:=104) h104 Thin19.thinBoundAt104
  have h106 := check_step (p:=Thin19.thinBoundAt) (n:=105) h105 Thin19.thinBoundAt105
  have h107 := check_step (p:=Thin19.thinBoundAt) (n:=106) h106 Thin19.thinBoundAt106
  have h108 := check_step (p:=Thin19.thinBoundAt) (n:=107) h107 Thin19.thinBoundAt107
  have h109 := check_step (p:=Thin19.thinBoundAt) (n:=108) h108 Thin19.thinBoundAt108
  have h110 := check_step (p:=Thin19.thinBoundAt) (n:=109) h109 Thin19.thinBoundAt109
  have h111 := check_step (p:=Thin19.thinBoundAt) (n:=110) h110 Thin19.thinBoundAt110
  have h112 := check_step (p:=Thin19.thinBoundAt) (n:=111) h111 Thin19.thinBoundAt111
  have h113 := check_step (p:=Thin19.thinBoundAt) (n:=112) h112 Thin19.thinBoundAt112
  have h114 := check_step (p:=Thin19.thinBoundAt) (n:=113) h113 Thin19.thinBoundAt113
  have h115 := check_step (p:=Thin19.thinBoundAt) (n:=114) h114 Thin19.thinBoundAt114
  have h116 := check_step (p:=Thin19.thinBoundAt) (n:=115) h115 Thin19.thinBoundAt115
  have h117 := check_step (p:=Thin19.thinBoundAt) (n:=116) h116 Thin19.thinBoundAt116
  have h118 := check_step (p:=Thin19.thinBoundAt) (n:=117) h117 Thin19.thinBoundAt117
  have h119 := check_step (p:=Thin19.thinBoundAt) (n:=118) h118 Thin19.thinBoundAt118
  have h120 := check_step (p:=Thin19.thinBoundAt) (n:=119) h119 Thin19.thinBoundAt119
  have h121 := check_step (p:=Thin19.thinBoundAt) (n:=120) h120 Thin19.thinBoundAt120
  have h122 := check_step (p:=Thin19.thinBoundAt) (n:=121) h121 Thin19.thinBoundAt121
  have h123 := check_step (p:=Thin19.thinBoundAt) (n:=122) h122 Thin19.thinBoundAt122
  have h124 := check_step (p:=Thin19.thinBoundAt) (n:=123) h123 Thin19.thinBoundAt123
  have h125 := check_step (p:=Thin19.thinBoundAt) (n:=124) h124 Thin19.thinBoundAt124
  have h126 := check_step (p:=Thin19.thinBoundAt) (n:=125) h125 Thin19.thinBoundAt125
  have h127 := check_step (p:=Thin19.thinBoundAt) (n:=126) h126 Thin19.thinBoundAt126
  have h128 := check_step (p:=Thin19.thinBoundAt) (n:=127) h127 Thin19.thinBoundAt127
  have h129 := check_step (p:=Thin19.thinBoundAt) (n:=128) h128 Thin19.thinBoundAt128
  have h130 := check_step (p:=Thin19.thinBoundAt) (n:=129) h129 Thin19.thinBoundAt129
  have h131 := check_step (p:=Thin19.thinBoundAt) (n:=130) h130 Thin19.thinBoundAt130
  have h132 := check_step (p:=Thin19.thinBoundAt) (n:=131) h131 Thin19.thinBoundAt131
  have h133 := check_step (p:=Thin19.thinBoundAt) (n:=132) h132 Thin19.thinBoundAt132
  have h134 := check_step (p:=Thin19.thinBoundAt) (n:=133) h133 Thin19.thinBoundAt133
  have h135 := check_step (p:=Thin19.thinBoundAt) (n:=134) h134 Thin19.thinBoundAt134
  have h136 := check_step (p:=Thin19.thinBoundAt) (n:=135) h135 Thin19.thinBoundAt135
  have h137 := check_step (p:=Thin19.thinBoundAt) (n:=136) h136 Thin19.thinBoundAt136
  have h138 := check_step (p:=Thin19.thinBoundAt) (n:=137) h137 Thin19.thinBoundAt137
  have h139 := check_step (p:=Thin19.thinBoundAt) (n:=138) h138 Thin19.thinBoundAt138
  have h140 := check_step (p:=Thin19.thinBoundAt) (n:=139) h139 Thin19.thinBoundAt139
  have h141 := check_step (p:=Thin19.thinBoundAt) (n:=140) h140 Thin19.thinBoundAt140
  exact h141
theorem Q10_29_35_xlab : labelsCheck Q10_29_35.x Q10_29_35_xt1 10 141 = true := by kernel_bool_refl
theorem Q10_29_35_ylab : labelsCheck Q10_29_35.y Q10_29_35_yt1 29 141 = true := by kernel_bool_refl
#print axioms Q10_29_35_old
#print axioms Q10_29_35_ub
#print axioms Q10_29_35_xlab
#print axioms Q10_29_35_ylab
end RectangularH3.QuotientBinary
