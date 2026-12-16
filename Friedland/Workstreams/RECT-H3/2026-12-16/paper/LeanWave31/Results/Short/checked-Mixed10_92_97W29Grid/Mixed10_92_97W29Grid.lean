import Mixed10_92_97W29B0
import Mixed10_92_97W29B1
import Mixed10_92_97W29B2
import Mixed10_92_97W29B3
import Mixed10_92_97W29B4
import Mixed10_92_97W29B5
import Mixed10_92_97W29B6
import Mixed10_92_97W29B7
import Mixed10_92_97W29B8
import Mixed10_92_97W29B9
import Mixed10_92_97W29B10
import Mixed10_92_97W29B11
import Mixed10_92_97W29B12
import Mixed10_92_97W29B13
import Mixed10_92_97W29B14
import Mixed10_92_97W29B15
import Mixed10_92_97W29B16
import Mixed10_92_97W29B17
import Mixed10_92_97W29B18
import Mixed10_92_97W29B19
import Mixed10_92_97W29B20
import Mixed10_92_97W29B21
import Mixed10_92_97W29B22
import Mixed10_92_97W29B23
import Mixed10_92_97W29B24
import Mixed10_92_97W29B25
import Mixed10_92_97W29B26
import Mixed10_92_97W29B27
import Mixed10_92_97W29B28
import Mixed10_92_97W29B29
import Mixed10_92_97W29B30
import Mixed10_92_97W29B31
import Mixed10_92_97W29B32
import Mixed10_92_97W29B33
import Mixed10_92_97W29B34
import Mixed10_92_97W29B35
import Mixed10_92_97W29B36
import Mixed10_92_97W29B37
import Mixed10_92_97W29B38
import Mixed10_92_97W29B39
import Mixed10_92_97W29B40
import Mixed10_92_97W29B41
import Mixed10_92_97W29B42
import Mixed10_92_97W29B43
import Mixed10_92_97W29B44
import Mixed10_92_97W29B45
import Mixed10_92_97W29B46
import Mixed10_92_97W29B47
import Mixed10_92_97W29B48
import Mixed10_92_97W29B49
import Mixed10_92_97W29B50
import Mixed10_92_97W29B51
import Mixed10_92_97W29B52
import Mixed10_92_97W29B53
import Mixed10_92_97W29B54
import Mixed10_92_97W29B55
import Mixed10_92_97W29B56
import Mixed10_92_97W29B57
import Mixed10_92_97W29B58
import Mixed10_92_97W29B59
import Mixed10_92_97W29B60
import Mixed10_92_97W29B61
import Mixed10_92_97W29B62
import Mixed10_92_97W29B63
import Mixed10_92_97W29B64
import Mixed10_92_97W29B65
import Mixed10_92_97W29B66
import Mixed10_92_97W29B67
import Mixed10_92_97W29B68
import Mixed10_92_97W29B69
import Mixed10_92_97W29B70
import Mixed10_92_97W29B71
import Mixed10_92_97W29B72
import Mixed10_92_97W29B73
import Mixed10_92_97W29B74
import Mixed10_92_97W29B150
import OrbitFiveRadixSound29
import Mathlib.Tactic.FinCases

namespace RectangularH3.OrbitFixed28.Five.Radix29
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

/-- A mixed-radix degree h uses either its own checked product or
that of its reflected degree. The degree 150 is fixed. -/
theorem radix_grid_10_92_97 : GridSpan 10 92 97 453 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply grid_of_independent_blocks (s:=3) (p:=5) (weightA 10 151) (weightB 10 92 151) (weightC 10 92 97 151)
  intro h
  fin_cases h
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=0) (e:=false) (by decide) D10_92_97h0_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=1) (e:=false) (by decide) D10_92_97h1_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=2) (e:=false) (by decide) D10_92_97h2_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=3) (e:=false) (by decide) D10_92_97h3_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=4) (e:=false) (by decide) D10_92_97h4_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=5) (e:=false) (by decide) D10_92_97h5_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=6) (e:=false) (by decide) D10_92_97h6_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=7) (e:=false) (by decide) D10_92_97h7_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=8) (e:=false) (by decide) D10_92_97h8_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=9) (e:=false) (by decide) D10_92_97h9_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=10) (e:=false) (by decide) D10_92_97h10_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=11) (e:=false) (by decide) D10_92_97h11_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=12) (e:=false) (by decide) D10_92_97h12_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=13) (e:=false) (by decide) D10_92_97h13_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=14) (e:=false) (by decide) D10_92_97h14_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=15) (e:=false) (by decide) D10_92_97h15_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=16) (e:=false) (by decide) D10_92_97h16_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=17) (e:=false) (by decide) D10_92_97h17_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=18) (e:=false) (by decide) D10_92_97h18_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=19) (e:=false) (by decide) D10_92_97h19_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=20) (e:=false) (by decide) D10_92_97h20_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=21) (e:=false) (by decide) D10_92_97h21_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=22) (e:=false) (by decide) D10_92_97h22_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=23) (e:=false) (by decide) D10_92_97h23_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=24) (e:=false) (by decide) D10_92_97h24_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=25) (e:=false) (by decide) D10_92_97h25_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=26) (e:=false) (by decide) D10_92_97h26_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=27) (e:=false) (by decide) D10_92_97h27_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=28) (e:=false) (by decide) D10_92_97h28_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=29) (e:=false) (by decide) D10_92_97h29_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=30) (e:=false) (by decide) D10_92_97h30_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=31) (e:=false) (by decide) D10_92_97h31_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=32) (e:=false) (by decide) D10_92_97h32_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=33) (e:=false) (by decide) D10_92_97h33_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=34) (e:=false) (by decide) D10_92_97h34_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=35) (e:=false) (by decide) D10_92_97h35_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=36) (e:=false) (by decide) D10_92_97h36_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=37) (e:=false) (by decide) D10_92_97h37_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=38) (e:=false) (by decide) D10_92_97h38_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=39) (e:=false) (by decide) D10_92_97h39_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=40) (e:=false) (by decide) D10_92_97h40_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=41) (e:=false) (by decide) D10_92_97h41_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=42) (e:=false) (by decide) D10_92_97h42_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=43) (e:=false) (by decide) D10_92_97h43_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=44) (e:=false) (by decide) D10_92_97h44_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=45) (e:=false) (by decide) D10_92_97h45_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=46) (e:=false) (by decide) D10_92_97h46_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=47) (e:=false) (by decide) D10_92_97h47_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=48) (e:=false) (by decide) D10_92_97h48_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=49) (e:=false) (by decide) D10_92_97h49_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=50) (e:=false) (by decide) D10_92_97h50_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=51) (e:=false) (by decide) D10_92_97h51_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=52) (e:=false) (by decide) D10_92_97h52_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=53) (e:=false) (by decide) D10_92_97h53_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=54) (e:=false) (by decide) D10_92_97h54_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=55) (e:=false) (by decide) D10_92_97h55_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=56) (e:=false) (by decide) D10_92_97h56_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=57) (e:=false) (by decide) D10_92_97h57_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=58) (e:=false) (by decide) D10_92_97h58_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=59) (e:=false) (by decide) D10_92_97h59_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=60) (e:=false) (by decide) D10_92_97h60_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=61) (e:=false) (by decide) D10_92_97h61_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=62) (e:=false) (by decide) D10_92_97h62_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=63) (e:=false) (by decide) D10_92_97h63_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=64) (e:=false) (by decide) D10_92_97h64_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=65) (e:=false) (by decide) D10_92_97h65_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=66) (e:=false) (by decide) D10_92_97h66_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=67) (e:=false) (by decide) D10_92_97h67_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=68) (e:=false) (by decide) D10_92_97h68_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=69) (e:=false) (by decide) D10_92_97h69_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=70) (e:=false) (by decide) D10_92_97h70_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=71) (e:=false) (by decide) D10_92_97h71_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=72) (e:=false) (by decide) D10_92_97h72_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=73) (e:=false) (by decide) D10_92_97h73_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=74) (e:=false) (by decide) D10_92_97h74_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=75) (e:=true) (by decide) D10_92_97h74_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=76) (e:=true) (by decide) D10_92_97h73_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=77) (e:=true) (by decide) D10_92_97h72_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=78) (e:=true) (by decide) D10_92_97h71_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=79) (e:=true) (by decide) D10_92_97h70_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=80) (e:=true) (by decide) D10_92_97h69_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=81) (e:=true) (by decide) D10_92_97h68_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=82) (e:=true) (by decide) D10_92_97h67_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=83) (e:=true) (by decide) D10_92_97h66_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=84) (e:=true) (by decide) D10_92_97h65_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=85) (e:=true) (by decide) D10_92_97h64_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=86) (e:=true) (by decide) D10_92_97h63_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=87) (e:=true) (by decide) D10_92_97h62_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=88) (e:=true) (by decide) D10_92_97h61_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=89) (e:=true) (by decide) D10_92_97h60_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=90) (e:=true) (by decide) D10_92_97h59_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=91) (e:=true) (by decide) D10_92_97h58_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=92) (e:=true) (by decide) D10_92_97h57_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=93) (e:=true) (by decide) D10_92_97h56_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=94) (e:=true) (by decide) D10_92_97h55_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=95) (e:=true) (by decide) D10_92_97h54_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=96) (e:=true) (by decide) D10_92_97h53_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=97) (e:=true) (by decide) D10_92_97h52_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=98) (e:=true) (by decide) D10_92_97h51_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=99) (e:=true) (by decide) D10_92_97h50_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=100) (e:=true) (by decide) D10_92_97h49_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=101) (e:=true) (by decide) D10_92_97h48_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=102) (e:=true) (by decide) D10_92_97h47_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=103) (e:=true) (by decide) D10_92_97h46_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=104) (e:=true) (by decide) D10_92_97h45_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=105) (e:=true) (by decide) D10_92_97h44_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=106) (e:=true) (by decide) D10_92_97h43_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=107) (e:=true) (by decide) D10_92_97h42_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=108) (e:=true) (by decide) D10_92_97h41_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=109) (e:=true) (by decide) D10_92_97h40_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=110) (e:=true) (by decide) D10_92_97h39_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=111) (e:=true) (by decide) D10_92_97h38_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=112) (e:=true) (by decide) D10_92_97h37_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=113) (e:=true) (by decide) D10_92_97h36_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=114) (e:=true) (by decide) D10_92_97h35_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=115) (e:=true) (by decide) D10_92_97h34_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=116) (e:=true) (by decide) D10_92_97h33_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=117) (e:=true) (by decide) D10_92_97h32_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=118) (e:=true) (by decide) D10_92_97h31_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=119) (e:=true) (by decide) D10_92_97h30_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=120) (e:=true) (by decide) D10_92_97h29_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=121) (e:=true) (by decide) D10_92_97h28_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=122) (e:=true) (by decide) D10_92_97h27_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=123) (e:=true) (by decide) D10_92_97h26_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=124) (e:=true) (by decide) D10_92_97h25_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=125) (e:=true) (by decide) D10_92_97h24_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=126) (e:=true) (by decide) D10_92_97h23_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=127) (e:=true) (by decide) D10_92_97h22_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=128) (e:=true) (by decide) D10_92_97h21_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=129) (e:=true) (by decide) D10_92_97h20_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=130) (e:=true) (by decide) D10_92_97h19_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=131) (e:=true) (by decide) D10_92_97h18_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=132) (e:=true) (by decide) D10_92_97h17_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=133) (e:=true) (by decide) D10_92_97h16_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=134) (e:=true) (by decide) D10_92_97h15_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=135) (e:=true) (by decide) D10_92_97h14_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=136) (e:=true) (by decide) D10_92_97h13_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=137) (e:=true) (by decide) D10_92_97h12_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=138) (e:=true) (by decide) D10_92_97h11_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=139) (e:=true) (by decide) D10_92_97h10_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=140) (e:=true) (by decide) D10_92_97h9_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=141) (e:=true) (by decide) D10_92_97h8_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=142) (e:=true) (by decide) D10_92_97h7_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=143) (e:=true) (by decide) D10_92_97h6_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=144) (e:=true) (by decide) D10_92_97h5_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=145) (e:=true) (by decide) D10_92_97h4_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=146) (e:=true) (by decide) D10_92_97h3_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=147) (e:=true) (by decide) D10_92_97h2_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=148) (e:=true) (by decide) D10_92_97h1_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=149) (e:=true) (by decide) D10_92_97h0_ok
  · exact has_block (a:=10) (b:=92) (c:=97) (s:=3) (n:=151) (h:=150) (e:=false) (by decide) D10_92_97h150_ok
#print axioms radix_grid_10_92_97
end RectangularH3.OrbitFixed28.Five.Radix29
