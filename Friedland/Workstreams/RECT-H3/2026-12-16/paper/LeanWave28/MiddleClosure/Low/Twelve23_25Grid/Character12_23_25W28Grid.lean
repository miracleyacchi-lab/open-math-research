import Character12_23_25W28B0
import Character12_23_25W28B1
import Character12_23_25W28B2
import Character12_23_25W28B3
import Character12_23_25W28B4
import Character12_23_25W28B5
import Character12_23_25W28B6
import Character12_23_25W28B7
import Character12_23_25W28B8
import Character12_23_25W28B9
import Character12_23_25W28B10
import Character12_23_25W28B11
import Character12_23_25W28B12
import Character12_23_25W28B13
import Character12_23_25W28B14
import Character12_23_25W28B15
import Character12_23_25W28B16
import OrbitBinary28
import OrbitBucketGrid28
import Mathlib.Tactic.FinCases
namespace RectangularH3.OrbitFixed28
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
theorem char_grid_12_23_25 : GridSpan 12 23 25 119 := by
  apply grid_of_independent_blocks (s:=7) (p:=2) (weightA 12 17) (weightB 12 23 17) (weightC 12 23 25 17)
  intro h
  fin_cases h
  · exact hasBlock_of_binary (a:=12) (b:=23) (c:=25) (s:=7) (n:=17) (h:=0) D12_23_25h0_ok
  · exact hasBlock_of_binary (a:=12) (b:=23) (c:=25) (s:=7) (n:=17) (h:=1) D12_23_25h1_ok
  · exact hasBlock_of_binary (a:=12) (b:=23) (c:=25) (s:=7) (n:=17) (h:=2) D12_23_25h2_ok
  · exact hasBlock_of_binary (a:=12) (b:=23) (c:=25) (s:=7) (n:=17) (h:=3) D12_23_25h3_ok
  · exact hasBlock_of_binary (a:=12) (b:=23) (c:=25) (s:=7) (n:=17) (h:=4) D12_23_25h4_ok
  · exact hasBlock_of_binary (a:=12) (b:=23) (c:=25) (s:=7) (n:=17) (h:=5) D12_23_25h5_ok
  · exact hasBlock_of_binary (a:=12) (b:=23) (c:=25) (s:=7) (n:=17) (h:=6) D12_23_25h6_ok
  · exact hasBlock_of_binary (a:=12) (b:=23) (c:=25) (s:=7) (n:=17) (h:=7) D12_23_25h7_ok
  · exact hasBlock_of_binary (a:=12) (b:=23) (c:=25) (s:=7) (n:=17) (h:=8) D12_23_25h8_ok
  · exact hasBlock_of_binary (a:=12) (b:=23) (c:=25) (s:=7) (n:=17) (h:=9) D12_23_25h9_ok
  · exact hasBlock_of_binary (a:=12) (b:=23) (c:=25) (s:=7) (n:=17) (h:=10) D12_23_25h10_ok
  · exact hasBlock_of_binary (a:=12) (b:=23) (c:=25) (s:=7) (n:=17) (h:=11) D12_23_25h11_ok
  · exact hasBlock_of_binary (a:=12) (b:=23) (c:=25) (s:=7) (n:=17) (h:=12) D12_23_25h12_ok
  · exact hasBlock_of_binary (a:=12) (b:=23) (c:=25) (s:=7) (n:=17) (h:=13) D12_23_25h13_ok
  · exact hasBlock_of_binary (a:=12) (b:=23) (c:=25) (s:=7) (n:=17) (h:=14) D12_23_25h14_ok
  · exact hasBlock_of_binary (a:=12) (b:=23) (c:=25) (s:=7) (n:=17) (h:=15) D12_23_25h15_ok
  · exact hasBlock_of_binary (a:=12) (b:=23) (c:=25) (s:=7) (n:=17) (h:=16) D12_23_25h16_ok
#print axioms char_grid_12_23_25
end RectangularH3.OrbitFixed28
