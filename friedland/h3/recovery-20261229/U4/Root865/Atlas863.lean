import Tab858_8_107
import Tab858_8_112
import Tab858_8_117
import Tab858_8_122
import Tab858_8_127
import Tab858_8_132
import Tab858_8_137
import Tab858_8_144
import Tab858_8_151
import Tab858_8_158
import Tab858_8_165
import Tab858_8_172
import Tab858_8_184
import Tab858_8_196
import Tab858_8_208
import Tab858_9_117
import Tab858_9_122
import Tab858_9_127
import Tab858_9_132
import Tab858_9_137
import Tab858_9_142
import Tab858_9_147
import Tab858_9_154
import Tab858_9_161
import Tab858_9_168
import Tab858_9_175
import Tab858_9_187
import Tab858_9_199
import Tab858_9_211
import Tab858_10_125
import Tab858_10_128
import Tab858_10_131
import Tab858_10_134
import Tab858_10_137
import Tab858_10_140
import Tab858_10_143
import Tab858_10_146
import Tab858_10_149
import Tab858_10_152
import Tab858_10_159
import Tab858_10_166
import Tab858_10_173
import Tab858_10_185
import Tab858_10_197
import Tab858_10_209
import Tab858_11_137
import Tab858_11_140
import Tab858_11_143
import Tab858_11_146
import Tab858_11_149
import Tab858_11_152
import Tab858_11_155
import Tab858_11_158
import Tab858_11_161
import Tab858_11_164
import Tab858_11_171
import Tab858_11_183
import Tab858_11_195
import Tab858_11_207
namespace RectangularH3.Upper.Ridge.Fine.Mini.Flight
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 105000

theorem slice863 {s l f n:Nat} (p:piece s f n=true) (lo:f≤l) (hi:l<f+n) : page s l=true := by
  unfold piece at p
  have k:=List.all_eq_true.mp p (l-f) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le lo] at k

theorem group8 (l:Nat) (low:107≤l) (hi:l≤215) : page 8 l=true := by
  by_cases x107:l<112
  · exact slice863 ok8_107 (by omega) (by omega)
  by_cases x112:l<117
  · exact slice863 ok8_112 (by omega) (by omega)
  by_cases x117:l<122
  · exact slice863 ok8_117 (by omega) (by omega)
  by_cases x122:l<127
  · exact slice863 ok8_122 (by omega) (by omega)
  by_cases x127:l<132
  · exact slice863 ok8_127 (by omega) (by omega)
  by_cases x132:l<137
  · exact slice863 ok8_132 (by omega) (by omega)
  by_cases x137:l<144
  · exact slice863 ok8_137 (by omega) (by omega)
  by_cases x144:l<151
  · exact slice863 ok8_144 (by omega) (by omega)
  by_cases x151:l<158
  · exact slice863 ok8_151 (by omega) (by omega)
  by_cases x158:l<165
  · exact slice863 ok8_158 (by omega) (by omega)
  by_cases x165:l<172
  · exact slice863 ok8_165 (by omega) (by omega)
  by_cases x172:l<184
  · exact slice863 ok8_172 (by omega) (by omega)
  by_cases x184:l<196
  · exact slice863 ok8_184 (by omega) (by omega)
  by_cases x196:l<208
  · exact slice863 ok8_196 (by omega) (by omega)
  by_cases x208:l<216
  · exact slice863 ok8_208 (by omega) (by omega)
  omega

theorem group9 (l:Nat) (low:117≤l) (hi:l≤215) : page 9 l=true := by
  by_cases x117:l<122
  · exact slice863 ok9_117 (by omega) (by omega)
  by_cases x122:l<127
  · exact slice863 ok9_122 (by omega) (by omega)
  by_cases x127:l<132
  · exact slice863 ok9_127 (by omega) (by omega)
  by_cases x132:l<137
  · exact slice863 ok9_132 (by omega) (by omega)
  by_cases x137:l<142
  · exact slice863 ok9_137 (by omega) (by omega)
  by_cases x142:l<147
  · exact slice863 ok9_142 (by omega) (by omega)
  by_cases x147:l<154
  · exact slice863 ok9_147 (by omega) (by omega)
  by_cases x154:l<161
  · exact slice863 ok9_154 (by omega) (by omega)
  by_cases x161:l<168
  · exact slice863 ok9_161 (by omega) (by omega)
  by_cases x168:l<175
  · exact slice863 ok9_168 (by omega) (by omega)
  by_cases x175:l<187
  · exact slice863 ok9_175 (by omega) (by omega)
  by_cases x187:l<199
  · exact slice863 ok9_187 (by omega) (by omega)
  by_cases x199:l<211
  · exact slice863 ok9_199 (by omega) (by omega)
  by_cases x211:l<216
  · exact slice863 ok9_211 (by omega) (by omega)
  omega

theorem group10 (l:Nat) (low:125≤l) (hi:l≤215) : page 10 l=true := by
  by_cases x125:l<128
  · exact slice863 ok10_125 (by omega) (by omega)
  by_cases x128:l<131
  · exact slice863 ok10_128 (by omega) (by omega)
  by_cases x131:l<134
  · exact slice863 ok10_131 (by omega) (by omega)
  by_cases x134:l<137
  · exact slice863 ok10_134 (by omega) (by omega)
  by_cases x137:l<140
  · exact slice863 ok10_137 (by omega) (by omega)
  by_cases x140:l<143
  · exact slice863 ok10_140 (by omega) (by omega)
  by_cases x143:l<146
  · exact slice863 ok10_143 (by omega) (by omega)
  by_cases x146:l<149
  · exact slice863 ok10_146 (by omega) (by omega)
  by_cases x149:l<152
  · exact slice863 ok10_149 (by omega) (by omega)
  by_cases x152:l<159
  · exact slice863 ok10_152 (by omega) (by omega)
  by_cases x159:l<166
  · exact slice863 ok10_159 (by omega) (by omega)
  by_cases x166:l<173
  · exact slice863 ok10_166 (by omega) (by omega)
  by_cases x173:l<185
  · exact slice863 ok10_173 (by omega) (by omega)
  by_cases x185:l<197
  · exact slice863 ok10_185 (by omega) (by omega)
  by_cases x197:l<209
  · exact slice863 ok10_197 (by omega) (by omega)
  by_cases x209:l<216
  · exact slice863 ok10_209 (by omega) (by omega)
  omega

theorem group11 (l:Nat) (low:137≤l) (hi:l≤215) : page 11 l=true := by
  by_cases x137:l<140
  · exact slice863 ok11_137 (by omega) (by omega)
  by_cases x140:l<143
  · exact slice863 ok11_140 (by omega) (by omega)
  by_cases x143:l<146
  · exact slice863 ok11_143 (by omega) (by omega)
  by_cases x146:l<149
  · exact slice863 ok11_146 (by omega) (by omega)
  by_cases x149:l<152
  · exact slice863 ok11_149 (by omega) (by omega)
  by_cases x152:l<155
  · exact slice863 ok11_152 (by omega) (by omega)
  by_cases x155:l<158
  · exact slice863 ok11_155 (by omega) (by omega)
  by_cases x158:l<161
  · exact slice863 ok11_158 (by omega) (by omega)
  by_cases x161:l<164
  · exact slice863 ok11_161 (by omega) (by omega)
  by_cases x164:l<171
  · exact slice863 ok11_164 (by omega) (by omega)
  by_cases x171:l<183
  · exact slice863 ok11_171 (by omega) (by omega)
  by_cases x183:l<195
  · exact slice863 ok11_183 (by omega) (by omega)
  by_cases x195:l<207
  · exact slice863 ok11_195 (by omega) (by omega)
  by_cases x207:l<216
  · exact slice863 ok11_207 (by omega) (by omega)
  omega

theorem book863 (s l : Nat) (lo:8≤s) (hi:s≤11) (start:first s≤l) (top:l≤215) : page s l=true := by
  have z:s=8 ∨ s=9 ∨ s=10 ∨ s=11:=by omega
  rcases z with rfl|rfl|rfl|rfl
  · exact group8 l start top
  · exact group9 l start top
  · exact group10 l start top
  exact group11 l start top
#print axioms book863
end RectangularH3.Upper.Ridge.Fine.Mini.Flight
