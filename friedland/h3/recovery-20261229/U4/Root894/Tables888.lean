import Map871
import Unit867_94
import Unit867_95
import Unit867_96
import Unit867_97
import Unit867_98
import Unit867_99
import Unit867_100
import Unit867_101
import Unit867_102
import Unit867_103
import Unit867_104
import Unit867_105
import Unit867_106
import Sieve872_9_94
import Sieve872_9_96
import Sieve872_9_98
import Sieve872_9_100
import Sieve872_9_102
import Sieve872_9_104
import Sieve872_9_106
import Sieve872_9_108
import Sieve872_9_110
import Sieve872_9_112
import Sieve872_9_114
import Sieve872_9_116
import Sieve872_10_94
import Sieve872_10_96
import Sieve872_10_98
import Sieve872_10_100
import Sieve872_10_102
import Sieve872_10_104
import Sieve872_10_106
import Sieve872_10_108
import Sieve872_10_110
import Sieve872_10_112
import Sieve872_10_114
import Sieve872_10_116
import Sieve872_10_118
import Sieve872_10_120
import Sieve872_10_122
import Sieve872_10_124
import Sieve872_11_94
import Sieve872_11_96
import Sieve872_11_98
import Sieve872_11_100
import Sieve872_11_102
import Sieve872_11_104
import Sieve872_11_106
import Sieve872_11_108
import Sieve872_11_110
import Sieve872_11_112
import Sieve872_11_114
import Sieve872_11_116
import Sieve872_11_118
import Sieve872_11_120
import Sieve872_11_122
import Sieve872_11_124
import Sieve872_11_126
import Sieve872_11_128
import Sieve872_11_130
import Sieve872_11_132
import Sieve872_11_134
import Sieve872_11_136
namespace RectangularH3.Upper.Ridge.Fine.Mini.Pool
set_option Elab.async false
set_option maxHeartbeats 41000000
set_option maxRecDepth 180000

theorem segment888 {s l f n:Nat} (p:part s f n=true) (lo:f≤l) (hi:l<f+n) : page s l=true := by
  unfold part at p
  have k:=List.all_eq_true.mp p (l-f) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le lo] at k

theorem eight888 (l:Nat) (lo:94≤l) (hi:l<107) : Exact.page l=true := by
  by_cases e94:l=94
  · rw [e94];exact Exact.checked94
  by_cases e95:l=95
  · rw [e95];exact Exact.checked95
  by_cases e96:l=96
  · rw [e96];exact Exact.checked96
  by_cases e97:l=97
  · rw [e97];exact Exact.checked97
  by_cases e98:l=98
  · rw [e98];exact Exact.checked98
  by_cases e99:l=99
  · rw [e99];exact Exact.checked99
  by_cases e100:l=100
  · rw [e100];exact Exact.checked100
  by_cases e101:l=101
  · rw [e101];exact Exact.checked101
  by_cases e102:l=102
  · rw [e102];exact Exact.checked102
  by_cases e103:l=103
  · rw [e103];exact Exact.checked103
  by_cases e104:l=104
  · rw [e104];exact Exact.checked104
  by_cases e105:l=105
  · rw [e105];exact Exact.checked105
  by_cases e106:l=106
  · rw [e106];exact Exact.checked106
  omega
theorem group888_9 (l:Nat) (lo:94≤l) (hi:l<117) : page 9 l=true := by
  by_cases p94:l<96
  · exact segment888 valid9_94 (by omega) (by omega)
  by_cases p96:l<98
  · exact segment888 valid9_96 (by omega) (by omega)
  by_cases p98:l<100
  · exact segment888 valid9_98 (by omega) (by omega)
  by_cases p100:l<102
  · exact segment888 valid9_100 (by omega) (by omega)
  by_cases p102:l<104
  · exact segment888 valid9_102 (by omega) (by omega)
  by_cases p104:l<106
  · exact segment888 valid9_104 (by omega) (by omega)
  by_cases p106:l<108
  · exact segment888 valid9_106 (by omega) (by omega)
  by_cases p108:l<110
  · exact segment888 valid9_108 (by omega) (by omega)
  by_cases p110:l<112
  · exact segment888 valid9_110 (by omega) (by omega)
  by_cases p112:l<114
  · exact segment888 valid9_112 (by omega) (by omega)
  by_cases p114:l<116
  · exact segment888 valid9_114 (by omega) (by omega)
  by_cases p116:l<118
  · exact segment888 valid9_116 (by omega) (by omega)
  omega
theorem group888_10 (l:Nat) (lo:94≤l) (hi:l<125) : page 10 l=true := by
  by_cases p94:l<96
  · exact segment888 valid10_94 (by omega) (by omega)
  by_cases p96:l<98
  · exact segment888 valid10_96 (by omega) (by omega)
  by_cases p98:l<100
  · exact segment888 valid10_98 (by omega) (by omega)
  by_cases p100:l<102
  · exact segment888 valid10_100 (by omega) (by omega)
  by_cases p102:l<104
  · exact segment888 valid10_102 (by omega) (by omega)
  by_cases p104:l<106
  · exact segment888 valid10_104 (by omega) (by omega)
  by_cases p106:l<108
  · exact segment888 valid10_106 (by omega) (by omega)
  by_cases p108:l<110
  · exact segment888 valid10_108 (by omega) (by omega)
  by_cases p110:l<112
  · exact segment888 valid10_110 (by omega) (by omega)
  by_cases p112:l<114
  · exact segment888 valid10_112 (by omega) (by omega)
  by_cases p114:l<116
  · exact segment888 valid10_114 (by omega) (by omega)
  by_cases p116:l<118
  · exact segment888 valid10_116 (by omega) (by omega)
  by_cases p118:l<120
  · exact segment888 valid10_118 (by omega) (by omega)
  by_cases p120:l<122
  · exact segment888 valid10_120 (by omega) (by omega)
  by_cases p122:l<124
  · exact segment888 valid10_122 (by omega) (by omega)
  by_cases p124:l<126
  · exact segment888 valid10_124 (by omega) (by omega)
  omega
theorem group888_11 (l:Nat) (lo:94≤l) (hi:l<137) : page 11 l=true := by
  by_cases p94:l<96
  · exact segment888 valid11_94 (by omega) (by omega)
  by_cases p96:l<98
  · exact segment888 valid11_96 (by omega) (by omega)
  by_cases p98:l<100
  · exact segment888 valid11_98 (by omega) (by omega)
  by_cases p100:l<102
  · exact segment888 valid11_100 (by omega) (by omega)
  by_cases p102:l<104
  · exact segment888 valid11_102 (by omega) (by omega)
  by_cases p104:l<106
  · exact segment888 valid11_104 (by omega) (by omega)
  by_cases p106:l<108
  · exact segment888 valid11_106 (by omega) (by omega)
  by_cases p108:l<110
  · exact segment888 valid11_108 (by omega) (by omega)
  by_cases p110:l<112
  · exact segment888 valid11_110 (by omega) (by omega)
  by_cases p112:l<114
  · exact segment888 valid11_112 (by omega) (by omega)
  by_cases p114:l<116
  · exact segment888 valid11_114 (by omega) (by omega)
  by_cases p116:l<118
  · exact segment888 valid11_116 (by omega) (by omega)
  by_cases p118:l<120
  · exact segment888 valid11_118 (by omega) (by omega)
  by_cases p120:l<122
  · exact segment888 valid11_120 (by omega) (by omega)
  by_cases p122:l<124
  · exact segment888 valid11_122 (by omega) (by omega)
  by_cases p124:l<126
  · exact segment888 valid11_124 (by omega) (by omega)
  by_cases p126:l<128
  · exact segment888 valid11_126 (by omega) (by omega)
  by_cases p128:l<130
  · exact segment888 valid11_128 (by omega) (by omega)
  by_cases p130:l<132
  · exact segment888 valid11_130 (by omega) (by omega)
  by_cases p132:l<134
  · exact segment888 valid11_132 (by omega) (by omega)
  by_cases p134:l<136
  · exact segment888 valid11_134 (by omega) (by omega)
  by_cases p136:l<138
  · exact segment888 valid11_136 (by omega) (by omega)
  omega

theorem rest888 (s l:Nat) (hs:9≤s) (ht:s≤11) (lo:94≤l) (hi:l<Flight.first s) : page s l=true := by
  have v:s=9 ∨ s=10 ∨ s=11:=by omega
  rcases v with rfl|rfl|rfl
  · exact group888_9 l lo hi
  · exact group888_10 l lo hi
  exact group888_11 l lo hi
#print axioms eight888
#print axioms rest888
end RectangularH3.Upper.Ridge.Fine.Mini.Pool
