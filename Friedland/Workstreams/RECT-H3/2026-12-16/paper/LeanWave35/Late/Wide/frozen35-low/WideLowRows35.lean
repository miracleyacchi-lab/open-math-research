import WideLowData35
namespace RectangularH3.Wide29.Low35
open SplitRoute25
set_option maxHeartbeats 90000000
set_option maxRecDepth 84000

private theorem bone0 : Route 1 1 1 0 0 0 1 := Route.arm
private theorem bone1 : Route 1 1 1 0 0 1 0 := Route.bc bone0
private theorem bone2 : Route 1 1 1 0 0 1 1 := Route.two
private theorem bone3 : Route 1 1 1 0 1 0 1 := Route.ab bone2
private theorem bone4 : Route 1 1 1 0 1 1 0 := Route.bc bone3
private theorem bone5 : Route 1 1 2 0 1 2 0 := Route.split 1 1 1 1 0 0 0 1 1 1 0 bone1 bone4
private theorem bone6 : Route 1 2 1 0 1 0 2 := Route.bc bone5
private theorem bone7 : Route 1 1 1 1 0 0 0 := Route.owner
private theorem bone8 : Route 1 1 2 1 0 1 0 := Route.split 1 1 1 1 0 1 0 0 1 0 0 bone2 bone7
private theorem bone9 : Route 1 2 1 1 0 0 1 := Route.bc bone8
private theorem bone10 : Route 1 2 2 1 1 0 1 := Route.split 1 2 1 1 0 1 1 0 0 0 1 bone6 bone9
private theorem bone11 : Route 2 1 2 1 0 1 1 := Route.ab bone10
private theorem bone12 : Route 2 2 1 1 0 1 1 := Route.bc bone11
private theorem bone13 : Route 1 1 1 0 1 0 0 := Route.ab bone1
private theorem bone14 : Route 1 1 2 0 1 1 0 := Route.split 1 1 1 1 0 0 0 1 1 0 0 bone1 bone13
private theorem bone15 : Route 1 2 1 0 1 0 1 := Route.bc bone14
private theorem bone16 : Route 1 2 2 0 2 0 1 := Route.split 1 2 1 1 0 0 1 1 0 0 1 bone15 bone15
private theorem bone17 : Route 2 1 2 0 0 2 1 := Route.ab bone16
private theorem bone18 : Route 2 2 1 0 0 1 2 := Route.bc bone17
private theorem bone19 : Route 2 2 2 1 0 2 1 := Route.split 2 2 1 1 1 0 0 0 1 1 1 bone12 bone18
private theorem bone20 : Route 2 2 2 1 0 1 2 := Route.bc bone19
private theorem bone21 : Route 2 2 2 1 1 0 2 := Route.ab bone20
private theorem bone22 : Route 2 2 4 2 1 1 1 := Route.split 2 2 2 2 1 1 0 1 1 0 1 bone20 bone21
private theorem bone23 : Route 2 4 2 2 1 1 1 := Route.bc bone22
private theorem bone24 : Route 2 2 1 0 1 0 2 := Route.ab bone18
private theorem bone25 : Route 2 2 2 0 1 1 2 := Route.split 2 2 1 1 0 0 0 1 1 0 2 bone18 bone24
private theorem bone26 : Route 1 1 2 1 0 0 0 := Route.split 1 1 1 1 0 1 0 0 0 0 0 bone0 bone7
private theorem bone27 : Route 1 2 1 1 0 0 0 := Route.bc bone26
private theorem bone28 : Route 1 2 2 1 1 0 0 := Route.split 1 2 1 1 1 0 0 1 0 0 0 bone27 bone15
private theorem bone29 : Route 2 1 2 1 0 1 0 := Route.ab bone28
private theorem bone30 : Route 2 2 1 1 0 0 1 := Route.bc bone29
private theorem bone31 : Route 2 2 2 1 0 1 1 := Route.split 2 2 1 1 1 0 0 0 0 1 1 bone30 bone18
private theorem bone32 : Route 2 2 4 1 1 2 1 := Route.split 2 2 2 2 0 1 1 0 1 1 1 bone25 bone31
private theorem bone33 : Route 2 4 2 1 1 1 2 := Route.bc bone32
private theorem bone34 : Route 2 4 4 3 2 2 0 := Route.split 2 4 2 2 2 1 1 1 1 1 0 bone23 bone33
private theorem bone35 : Route 2 4 4 3 2 0 2 := Route.bc bone34
private theorem bone36 : Route 4 2 4 3 0 2 2 := Route.ab bone35
private theorem bone37 : Route 4 4 2 3 0 2 2 := Route.bc bone36
private theorem bone38 : Route 2 2 4 2 0 3 0 := Route.split 2 2 2 2 1 1 0 0 1 2 0 bone31 bone19
private theorem bone39 : Route 2 4 2 2 0 0 3 := Route.bc bone38
private theorem bone40 : Route 1 1 2 0 0 2 0 := Route.split 1 1 1 1 0 0 0 0 1 1 0 bone1 bone1
private theorem bone41 : Route 1 2 1 0 0 0 2 := Route.bc bone40
private theorem bone42 : Route 1 2 2 0 0 0 2 := Route.split 1 2 1 1 0 0 0 0 0 0 2 bone41 bone41
private theorem bone43 : Route 2 1 2 0 0 0 2 := Route.ab bone42
private theorem bone44 : Route 2 2 1 0 0 2 0 := Route.bc bone43
private theorem bone45 : Route 2 2 3 0 3 3 0 := Route.small inverse_check
private theorem bone46 : Route 2 2 4 0 3 5 0 := Route.split 2 2 1 3 0 0 0 3 2 3 0 bone44 bone45
private theorem bone47 : Route 2 4 2 0 3 0 5 := Route.bc bone46
private theorem bone48 : Route 2 4 4 2 3 0 3 := Route.split 2 4 2 2 2 0 0 3 0 0 3 bone39 bone47
private theorem bone49 : Route 4 2 4 2 0 3 3 := Route.ab bone48
private theorem bone50 : Route 4 4 2 2 0 3 3 := Route.bc bone49
private theorem bone51 : Route 4 4 4 5 0 5 0 := Route.split 4 4 2 2 3 2 0 0 2 3 0 bone37 bone50
private theorem bone52 : Route 4 4 4 5 0 0 5 := Route.bc bone51
private theorem bone53 : Route 4 4 8 10 0 0 0 := Route.split 4 4 4 4 5 5 0 0 0 0 0 bone52 bone52
theorem tiny0 : Route 4 4 8 10 0 0 0 := bone53
#print axioms tiny0
private theorem bone54 : Route 1 1 3 0 1 2 0 := Route.split 1 1 1 2 0 0 0 1 1 1 0 bone1 bone14
private theorem bone55 : Route 1 1 3 0 2 1 0 := Route.ab bone54
private theorem bone56 : Route 1 3 1 0 2 0 1 := Route.bc bone55
private theorem bone57 : Route 1 1 3 0 1 3 0 := Route.split 1 1 1 2 0 0 0 1 1 2 0 bone1 bone5
private theorem bone58 : Route 1 1 3 0 3 1 0 := Route.ab bone57
private theorem bone59 : Route 1 3 1 0 3 0 1 := Route.bc bone58
private theorem bone60 : Route 1 3 2 0 5 0 1 := Route.split 1 3 1 1 0 0 2 3 0 0 1 bone56 bone59
private theorem bone61 : Route 1 1 2 1 1 0 0 := Route.ab bone8
private theorem bone62 : Route 1 2 1 1 1 0 0 := Route.bc bone61
private theorem bone63 : Route 1 2 2 1 2 0 0 := Route.split 1 2 1 1 1 0 1 1 0 0 0 bone62 bone15
private theorem bone64 : Route 1 2 3 1 3 0 0 := Route.split 1 2 1 2 0 1 1 2 0 0 0 bone15 bone63
private theorem bone65 : Route 1 3 2 1 3 0 0 := Route.bc bone64
private theorem bone66 : Route 1 3 3 1 5 0 0 := Route.split 1 3 1 2 0 1 2 3 0 0 0 bone56 bone65
private theorem bone67 : Route 1 3 5 1 10 0 0 := Route.split 1 3 2 3 0 1 5 5 0 0 0 bone60 bone66
private theorem bone68 : Route 3 1 5 1 0 10 0 := Route.ab bone67
private theorem bone69 : Route 3 5 1 1 0 0 10 := Route.bc bone68
private theorem bone70 : Route 3 5 2 2 0 0 9 := Route.split 3 5 1 1 1 1 0 0 0 0 9 bone69 bone69
private theorem bone71 : Route 1 2 2 0 1 0 2 := Route.split 1 2 1 1 0 0 1 0 0 0 2 bone6 bone41
private theorem bone72 : Route 1 2 2 0 1 2 0 := Route.bc bone71
private theorem bone73 : Route 1 3 1 0 1 0 2 := Route.bc bone54
private theorem bone74 : Route 1 3 2 0 2 0 2 := Route.split 1 3 1 1 0 0 1 1 0 0 2 bone73 bone73
private theorem bone75 : Route 1 2 3 0 2 2 0 := Route.bc bone74
private theorem bone76 : Route 1 2 5 0 3 4 0 := Route.split 1 2 2 3 0 0 1 2 2 2 0 bone72 bone75
private theorem bone77 : Route 2 1 5 0 4 3 0 := Route.ab bone76
private theorem bone78 : Route 2 5 1 0 4 0 3 := Route.bc bone77
private theorem bone79 : Route 1 1 2 0 2 0 0 := Route.ab bone40
private theorem bone80 : Route 1 2 1 0 2 0 0 := Route.bc bone79
private theorem bone81 : Route 1 2 2 0 4 0 0 := Route.split 1 2 1 1 0 0 2 2 0 0 0 bone80 bone80
private theorem bone82 : Route 2 1 2 0 0 4 0 := Route.ab bone81
private theorem bone83 : Route 2 2 1 0 0 0 4 := Route.bc bone82
private theorem bone84 : Route 2 2 2 0 0 0 4 := Route.split 2 2 1 1 0 0 0 0 0 0 4 bone83 bone83
private theorem bone85 : Route 2 2 2 0 0 4 0 := Route.bc bone84
private theorem bone86 : Route 2 2 5 0 3 7 0 := Route.split 2 2 2 3 0 0 0 3 4 3 0 bone85 bone45
private theorem bone87 : Route 2 2 5 0 7 3 0 := Route.ab bone86
private theorem bone88 : Route 2 5 2 0 7 0 3 := Route.bc bone87
private theorem bone89 : Route 2 5 3 0 11 0 3 := Route.split 2 5 1 2 0 0 4 7 0 0 3 bone78 bone88
private theorem bone90 : Route 2 3 5 0 11 3 0 := Route.bc bone89
private theorem bone91 : Route 3 2 5 0 3 11 0 := Route.ab bone90
private theorem bone92 : Route 3 5 2 0 3 0 11 := Route.bc bone91
private theorem bone93 : Route 3 5 4 2 3 0 9 := Route.split 3 5 2 2 2 0 0 3 0 0 9 bone70 bone92
private theorem bone94 : Route 3 4 5 2 3 9 0 := Route.bc bone93
private theorem bone95 : Route 4 3 5 2 9 3 0 := Route.ab bone94
private theorem bone96 : Route 4 5 3 2 9 0 3 := Route.bc bone95
private theorem bone97 : Route 1 3 2 0 4 0 1 := Route.split 1 3 1 1 0 0 2 2 0 0 1 bone56 bone56
private theorem bone98 : Route 1 2 3 1 2 0 0 := Route.split 1 2 1 2 0 1 1 1 0 0 0 bone15 bone28
private theorem bone99 : Route 1 3 2 1 2 0 0 := Route.bc bone98
private theorem bone100 : Route 1 3 3 1 4 0 0 := Route.split 1 3 1 2 0 1 2 2 0 0 0 bone56 bone99
private theorem bone101 : Route 1 3 5 1 8 0 0 := Route.split 1 3 2 3 0 1 4 4 0 0 0 bone97 bone100
private theorem bone102 : Route 3 1 5 1 0 8 0 := Route.ab bone101
private theorem bone103 : Route 3 5 1 1 0 0 8 := Route.bc bone102
private theorem bone104 : Route 3 5 2 2 0 0 7 := Route.split 3 5 1 1 1 1 0 0 0 0 7 bone103 bone103
private theorem bone105 : Route 2 2 3 1 0 2 1 := Route.split 2 2 1 2 0 1 0 0 1 1 1 bone18 bone31
private theorem bone106 : Route 2 2 3 1 2 0 1 := Route.ab bone105
private theorem bone107 : Route 2 3 2 1 2 1 0 := Route.bc bone106
private theorem bone108 : Route 1 3 3 0 6 0 1 := Route.split 1 3 1 2 0 0 2 4 0 0 1 bone56 bone97
private theorem bone109 : Route 3 1 3 0 0 6 1 := Route.ab bone108
private theorem bone110 : Route 3 3 1 0 0 1 6 := Route.bc bone109
private theorem bone111 : Route 3 3 1 0 1 0 6 := Route.ab bone110
private theorem bone112 : Route 3 3 2 0 1 1 6 := Route.split 3 3 1 1 0 0 0 1 1 0 6 bone110 bone111
private theorem bone113 : Route 3 2 3 0 1 6 1 := Route.bc bone112
private theorem bone114 : Route 2 3 3 0 6 1 1 := Route.ab bone113
private theorem bone115 : Route 2 3 5 1 8 2 0 := Route.split 2 3 2 3 1 0 2 6 1 1 0 bone107 bone114
private theorem bone116 : Route 3 2 5 1 2 8 0 := Route.ab bone115
private theorem bone117 : Route 3 5 2 1 2 0 8 := Route.bc bone116
private theorem bone118 : Route 3 5 4 3 2 0 6 := Route.split 3 5 2 2 2 1 0 2 0 0 6 bone104 bone117
private theorem bone119 : Route 3 4 5 3 2 6 0 := Route.bc bone118
private theorem bone120 : Route 4 3 5 3 6 2 0 := Route.ab bone119
private theorem bone121 : Route 4 5 3 3 6 0 2 := Route.bc bone120
private theorem bone122 : Route 4 5 6 5 15 0 0 := Route.split 4 5 3 3 2 3 9 6 0 0 0 bone96 bone121
private theorem bone123 : Route 5 4 6 5 0 15 0 := Route.ab bone122
private theorem bone124 : Route 5 6 4 5 0 0 15 := Route.bc bone123
private theorem bone125 : Route 5 6 8 10 0 0 10 := Route.split 5 6 4 4 5 5 0 0 0 0 10 bone124 bone124
private theorem bone126 : Route 5 6 16 20 0 0 0 := Route.split 5 6 8 8 10 10 0 0 0 0 0 bone125 bone125
theorem tiny1 : Route 5 6 16 20 0 0 0 := bone126
#print axioms tiny1
private theorem bone127 : Route 2 1 3 0 2 2 0 := Route.ab bone75
private theorem bone128 : Route 2 3 1 0 2 0 2 := Route.bc bone127
private theorem bone129 : Route 2 2 2 1 1 0 1 := Route.ab bone31
private theorem bone130 : Route 2 2 3 1 1 1 1 := Route.split 2 2 1 2 0 1 0 1 1 0 1 bone18 bone129
private theorem bone131 : Route 2 3 2 1 1 1 1 := Route.bc bone130
private theorem bone132 : Route 2 3 3 1 3 1 1 := Route.split 2 3 1 2 0 1 2 1 0 1 1 bone128 bone131
private theorem bone133 : Route 3 2 3 1 1 3 1 := Route.ab bone132
private theorem bone134 : Route 3 3 2 1 1 1 3 := Route.bc bone133
private theorem bone135 : Route 1 1 2 0 0 1 1 := Route.split 1 1 1 1 0 0 0 0 0 1 1 bone0 bone2
private theorem bone136 : Route 1 2 1 0 0 1 1 := Route.bc bone135
private theorem bone137 : Route 1 2 2 0 1 1 1 := Route.split 1 2 1 1 0 0 1 0 0 1 1 bone15 bone136
private theorem bone138 : Route 1 2 3 0 2 1 1 := Route.split 1 2 1 2 0 0 1 1 0 1 1 bone15 bone137
private theorem bone139 : Route 2 1 3 0 1 2 1 := Route.ab bone138
private theorem bone140 : Route 2 3 1 0 1 1 2 := Route.bc bone139
private theorem bone141 : Route 1 1 3 1 0 1 0 := Route.split 1 1 1 2 0 1 0 0 0 1 0 bone0 bone8
private theorem bone142 : Route 1 3 1 1 0 0 1 := Route.bc bone141
private theorem bone143 : Route 1 3 2 1 1 0 1 := Route.split 1 3 1 1 1 0 0 1 0 0 1 bone142 bone73
private theorem bone144 : Route 1 2 3 1 1 1 0 := Route.bc bone143
private theorem bone145 : Route 2 1 3 1 1 1 0 := Route.ab bone144
private theorem bone146 : Route 2 3 1 1 1 0 1 := Route.bc bone145
private theorem bone147 : Route 2 3 2 1 2 1 1 := Route.split 2 3 1 1 1 0 1 1 0 1 1 bone146 bone140
private theorem bone148 : Route 2 3 3 1 3 2 1 := Route.split 2 3 1 2 0 1 1 2 1 1 1 bone140 bone147
private theorem bone149 : Route 2 3 3 1 3 1 2 := Route.bc bone148
private theorem bone150 : Route 3 2 3 1 1 3 2 := Route.ab bone149
private theorem bone151 : Route 3 3 2 1 1 2 3 := Route.bc bone150
private theorem bone152 : Route 3 3 4 2 2 3 2 := Route.split 3 3 2 2 1 1 1 1 1 2 2 bone134 bone151
private theorem bone153 : Route 3 3 4 2 3 2 2 := Route.ab bone152
private theorem bone154 : Route 3 4 3 2 3 2 2 := Route.bc bone153
private theorem bone155 : Route 3 3 4 2 2 2 2 := Route.split 3 3 2 2 1 1 1 1 1 1 2 bone134 bone134
private theorem bone156 : Route 3 4 3 2 2 2 2 := Route.bc bone155
private theorem bone157 : Route 3 4 6 4 5 4 0 := Route.split 3 4 3 3 2 2 3 2 2 2 0 bone154 bone156
private theorem bone158 : Route 4 3 6 4 4 5 0 := Route.ab bone157
private theorem bone159 : Route 4 6 3 4 4 0 5 := Route.bc bone158
private theorem bone160 : Route 2 2 6 2 2 2 0 := Route.split 2 2 3 3 1 1 1 1 1 1 0 bone130 bone130
private theorem bone161 : Route 2 6 2 2 2 0 2 := Route.bc bone160
private theorem bone162 : Route 2 2 2 0 1 2 1 := Route.bc bone25
private theorem bone163 : Route 2 2 2 1 1 1 0 := Route.bc bone129
private theorem bone164 : Route 2 2 4 1 2 3 0 := Route.split 2 2 2 2 1 0 1 1 1 2 0 bone163 bone162
private theorem bone165 : Route 2 2 6 1 3 5 0 := Route.split 2 2 2 4 0 1 1 2 2 3 0 bone162 bone164
private theorem bone166 : Route 2 2 6 1 5 3 0 := Route.ab bone165
private theorem bone167 : Route 2 6 2 1 5 0 3 := Route.bc bone166
private theorem bone168 : Route 2 6 4 3 7 0 1 := Route.split 2 6 2 2 2 1 2 5 0 0 1 bone161 bone167
private theorem bone169 : Route 2 4 6 3 7 1 0 := Route.bc bone168
private theorem bone170 : Route 4 2 6 3 1 7 0 := Route.ab bone169
private theorem bone171 : Route 4 6 2 3 1 0 7 := Route.bc bone170
private theorem bone172 : Route 2 2 2 0 2 1 1 := Route.ab bone162
private theorem bone173 : Route 2 2 6 1 4 4 0 := Route.split 2 2 2 4 0 1 2 2 1 3 0 bone172 bone164
private theorem bone174 : Route 2 6 2 1 4 0 4 := Route.bc bone173
private theorem bone175 : Route 2 6 4 2 8 0 3 := Route.split 2 6 2 2 1 1 4 4 0 0 3 bone174 bone174
private theorem bone176 : Route 2 4 6 2 8 3 0 := Route.bc bone175
private theorem bone177 : Route 4 2 6 2 3 8 0 := Route.ab bone176
private theorem bone178 : Route 4 6 2 2 3 0 8 := Route.bc bone177
private theorem bone179 : Route 4 6 4 5 4 0 5 := Route.split 4 6 2 2 3 2 1 3 0 0 5 bone171 bone178
private theorem bone180 : Route 4 4 6 5 4 5 0 := Route.bc bone179
private theorem bone181 : Route 4 4 6 5 5 4 0 := Route.ab bone180
private theorem bone182 : Route 4 6 4 5 5 0 4 := Route.bc bone181
private theorem bone183 : Route 4 6 7 9 9 0 0 := Route.split 4 6 3 4 4 5 4 5 0 0 0 bone159 bone182
private theorem bone184 : Route 6 4 7 9 0 9 0 := Route.ab bone183
private theorem bone185 : Route 6 7 4 9 0 0 9 := Route.bc bone184
private theorem bone186 : Route 6 7 8 18 0 0 0 := Route.split 6 7 4 4 9 9 0 0 0 0 0 bone185 bone185
theorem tiny2 : Route 6 7 8 18 0 0 0 := bone186
#print axioms tiny2
private theorem bone187 : Route 1 3 4 1 6 0 0 := Route.split 1 3 2 2 0 1 4 2 0 0 0 bone97 bone99
private theorem bone188 : Route 3 1 4 1 0 6 0 := Route.ab bone187
private theorem bone189 : Route 3 4 1 1 0 0 6 := Route.bc bone188
private theorem bone190 : Route 3 4 2 2 0 0 5 := Route.split 3 4 1 1 1 1 0 0 0 0 5 bone189 bone189
private theorem bone191 : Route 2 1 2 0 0 1 2 := Route.ab bone71
private theorem bone192 : Route 2 2 1 0 0 2 1 := Route.bc bone191
private theorem bone193 : Route 2 2 3 0 1 4 1 := Route.split 2 2 1 2 0 0 0 1 2 2 1 bone192 bone162
private theorem bone194 : Route 2 2 3 0 4 1 1 := Route.ab bone193
private theorem bone195 : Route 2 3 2 0 4 1 1 := Route.bc bone194
private theorem bone196 : Route 2 3 4 1 6 2 0 := Route.split 2 3 2 2 1 0 2 4 1 1 0 bone107 bone195
private theorem bone197 : Route 3 2 4 1 2 6 0 := Route.ab bone196
private theorem bone198 : Route 3 4 2 1 2 0 6 := Route.bc bone197
private theorem bone199 : Route 3 4 4 3 2 0 4 := Route.split 3 4 2 2 2 1 0 2 0 0 4 bone190 bone198
private theorem bone200 : Route 4 3 4 3 0 2 4 := Route.ab bone199
private theorem bone201 : Route 4 4 3 3 0 4 2 := Route.bc bone200
private theorem bone202 : Route 2 2 4 0 5 3 0 := Route.ab bone46
private theorem bone203 : Route 2 4 2 0 5 0 3 := Route.bc bone202
private theorem bone204 : Route 2 4 4 0 10 0 3 := Route.split 2 4 2 2 0 0 5 5 0 0 3 bone203 bone203
private theorem bone205 : Route 4 2 4 0 0 10 3 := Route.ab bone204
private theorem bone206 : Route 4 4 2 0 0 3 10 := Route.bc bone205
private theorem bone207 : Route 1 2 4 1 3 0 0 := Route.split 1 2 2 2 0 1 2 1 0 0 0 bone16 bone28
private theorem bone208 : Route 1 4 2 1 3 0 0 := Route.bc bone207
private theorem bone209 : Route 1 1 4 0 1 3 0 := Route.split 1 1 2 2 0 0 0 1 2 1 0 bone40 bone14
private theorem bone210 : Route 1 1 4 0 3 1 0 := Route.ab bone209
private theorem bone211 : Route 1 4 1 0 3 0 1 := Route.bc bone210
private theorem bone212 : Route 1 4 2 0 6 0 1 := Route.split 1 4 1 1 0 0 3 3 0 0 1 bone211 bone211
private theorem bone213 : Route 1 4 4 1 9 0 0 := Route.split 1 4 2 2 1 0 3 6 0 0 0 bone208 bone212
private theorem bone214 : Route 4 1 4 1 0 9 0 := Route.ab bone213
private theorem bone215 : Route 4 4 1 1 0 0 9 := Route.bc bone214
private theorem bone216 : Route 4 4 2 2 0 0 8 := Route.split 4 4 1 1 1 1 0 0 0 0 8 bone215 bone215
private theorem bone217 : Route 4 4 4 2 0 3 8 := Route.split 4 4 2 2 0 2 0 0 3 0 8 bone206 bone216
private theorem bone218 : Route 4 4 4 2 0 8 3 := Route.bc bone217
private theorem bone219 : Route 4 4 7 5 0 12 0 := Route.split 4 4 3 4 3 2 0 0 4 8 0 bone201 bone218
private theorem bone220 : Route 4 4 7 5 12 0 0 := Route.ab bone219
private theorem bone221 : Route 4 7 4 5 12 0 0 := Route.bc bone220
private theorem bone222 : Route 7 4 4 5 0 12 0 := Route.ab bone221
theorem tiny3 : Route 7 4 4 5 0 12 0 := bone222
#print axioms tiny3
def keys3 : List (Nat × Nat) := [(12, 17), (12, 16), (12, 14), (12, 13), (12, 11), (12, 10), (12, 8), (12, 7), (12, 5), (12, 4), (11, 16), (11, 14), (11, 13), (11, 11), (11, 10), (11, 8), (11, 7), (11, 5), (11, 4), (10, 14), (10, 13), (10, 11), (10, 10), (10, 8), (10, 7), (10, 5), (10, 4), (9, 13), (9, 11), (9, 10), (9, 8), (9, 7), (9, 5), (9, 4), (8, 11), (8, 10), (8, 8), (8, 7), (8, 5), (8, 4), (7, 10), (7, 8), (7, 7), (7, 5), (7, 4), (6, 8), (6, 7), (6, 5), (6, 4), (5, 7), (5, 5), (5, 4), (4, 5), (4, 4)]
theorem rows3 : Rows 3 keys3 := by
  low_rows_35 3 "1
5 1 1 1 0 0 0 1 0
4 1 1 1 0 0 1 0 1
6 1 1 1 1 0 0 0 1 1 0 0 1 2
5 1 1 2 0 1 1 0 3
6 1 2 1 1 0 0 1 1 0 0 1 4 4
4 1 2 2 0 2 0 1 5
5 2 1 2 0 0 2 1 6
0
6 1 1 1 1 0 1 0 0 0 0 0 0 8
5 1 1 2 1 0 0 0 9
6 1 2 1 1 1 0 0 1 0 0 0 10 4
4 1 2 2 1 1 0 0 11
5 2 1 2 1 0 1 0 12
6 2 2 1 1 1 0 0 0 0 1 1 13 7
4 2 2 2 1 0 1 1 14
6 2 2 1 2 0 1 0 1 1 0 1 7 15
5 2 2 3 1 1 1 1 16
6 2 3 2 2 1 1 1 1 1 1 0 17 17
4 2 3 4 2 2 2 0 18
5 3 2 4 2 2 2 0 19
6 3 4 2 2 2 2 2 2 0 0 0 20 20
4 3 4 4 4 4 0 0 21
7 4 4 4 4 4 22
6 1 1 1 2 0 0 0 1 1 1 0 1 3
5 1 1 3 0 1 2 0 23
6 1 3 1 1 0 0 1 1 0 0 2 24 24
5 1 3 2 0 2 0 2 25
4 1 2 3 0 2 2 0 26
5 2 1 3 0 2 2 0 27
4 2 2 1 0 0 1 2 7
6 2 2 1 1 0 0 0 1 1 0 2 7 29
6 2 2 1 2 0 0 0 1 1 1 2 7 30
5 2 2 3 0 1 2 2 31
6 2 3 1 2 0 0 2 1 0 2 2 28 32
4 2 3 3 0 3 2 2 33
5 3 2 3 0 2 3 2 34
6 1 2 1 2 0 1 1 1 0 0 0 4 11
4 1 2 3 1 2 0 0 36
5 2 1 3 1 0 2 0 37
6 2 3 1 1 1 1 0 0 0 0 1 38 38
6 2 3 1 2 1 2 0 0 0 0 0 38 39
4 2 3 3 3 0 0 0 40
5 3 2 3 3 0 0 0 41
6 3 3 2 2 0 3 2 0 2 0 0 35 42
5 3 3 4 3 2 2 0 43
4 2 2 3 0 1 2 2 31
5 2 2 3 0 2 1 2 45
6 2 2 1 2 0 1 0 0 1 1 1 7 14
4 2 2 3 1 0 2 1 47
5 2 2 3 1 2 0 1 48
6 2 3 2 2 0 1 2 2 2 1 0 46 49
4 2 3 4 1 4 3 0 50
5 3 2 4 1 3 4 0 51
6 3 4 2 2 1 1 3 3 0 0 3 52 52
6 3 4 3 4 3 2 2 6 0 0 0 44 53
4 3 4 7 5 8 0 0 54
7 4 5 4 7 8 55
4 1 1 3 0 1 2 0 23
5 1 1 3 0 2 1 0 56
6 1 3 1 1 0 0 2 2 0 0 1 57 57
5 1 2 3 1 2 0 0 36
6 1 3 1 2 0 1 2 2 0 0 0 57 59
6 1 3 2 3 0 1 4 4 0 0 0 58 60
4 1 3 5 1 8 0 0 61
5 3 1 5 1 0 8 0 62
6 1 3 1 2 0 0 2 4 0 0 1 57 58
4 1 3 3 0 6 0 1 64
5 3 1 3 0 0 6 1 65
4 3 3 1 0 0 1 6 66
6 3 3 1 1 0 0 0 1 1 0 6 66 67
5 3 3 2 0 1 1 6 68
4 3 2 3 0 1 6 1 69
6 2 3 2 3 1 0 2 6 1 1 0 49 70
4 2 3 5 1 8 2 0 71
5 3 2 5 1 2 8 0 72
6 3 5 1 2 1 1 0 2 0 0 7 63 73
5 3 5 3 2 2 0 7 74
4 3 3 5 2 2 7 0 75
5 3 3 5 2 7 2 0 76
6 3 5 3 3 2 2 7 7 0 0 0 77 77
4 3 5 6 4 14 0 0 78
7 5 4 5 6 14 79
4 1 3 3 1 4 0 0 60
5 3 1 3 1 0 4 0 80
6 3 3 1 1 1 1 0 0 0 0 3 81 81
6 3 3 1 2 1 2 0 0 0 0 2 81 82
6 3 3 2 3 2 3 0 0 0 0 0 82 83
5 3 3 5 5 0 0 0 84
4 3 5 3 5 0 0 0 85
7 5 5 5 3 0 86
5 2 2 3 1 0 2 1 47
6 2 3 1 2 1 1 0 0 0 1 1 38 87
4 2 3 3 2 0 1 1 88
5 3 2 3 2 1 0 1 89
6 1 3 1 2 0 0 1 2 0 0 2 24 25
4 1 3 3 0 3 0 2 91
5 3 1 3 0 0 3 2 92
6 3 3 1 2 0 0 0 2 2 2 3 93 35
5 3 3 3 0 2 4 3 94
4 3 3 3 0 2 3 4 95
5 3 3 3 0 3 2 4 96
6 3 3 2 3 2 0 1 3 1 4 0 90 97
5 3 3 5 2 4 5 0 98
5 3 3 3 3 0 0 2 83
6 3 3 2 3 0 3 2 0 2 2 0 35 100
5 3 3 5 3 2 4 0 101
6 3 5 3 3 2 3 4 2 0 0 2 99 102
6 3 5 3 6 2 5 4 6 0 0 0 99 103
4 3 5 9 7 10 0 0 104
7 5 7 5 9 10 105
5 3 5 6 4 14 0 0 78
4 3 6 5 4 14 0 0 106
7 6 4 6 5 14 107
6 2 3 2 2 1 0 1 1 1 2 1 17 32
6 2 3 2 4 1 1 1 2 1 3 0 17 108
4 2 3 6 2 3 4 0 109
5 3 2 6 2 4 3 0 110
6 1 2 1 2 0 0 1 2 0 0 1 4 5
4 1 2 3 0 3 0 1 112
5 2 1 3 0 0 3 1 113
3
5 2 2 3 0 3 3 0 115
6 2 3 1 2 0 0 0 3 1 0 3 114 116
4 2 3 3 0 3 1 3 117
5 3 2 3 0 1 3 3 118
6 3 3 2 2 0 3 1 0 3 0 0 119 42
6 3 3 2 4 0 3 1 1 3 3 0 119 120
4 3 3 6 3 2 6 0 121
5 3 3 6 3 6 2 0 122
6 3 6 2 3 2 3 4 6 0 0 0 111 123
4 3 6 5 5 10 0 0 124
7 6 5 6 5 10 125
6 2 3 1 2 1 0 0 3 0 0 2 38 116
4 2 3 3 1 3 0 2 126
5 3 2 3 1 0 3 2 127
6 2 3 1 2 0 1 2 1 0 1 1 28 17
4 2 3 3 1 3 1 1 129
5 3 2 3 1 1 3 1 130
6 3 3 2 2 1 1 0 1 2 1 2 128 131
6 3 3 2 2 1 1 1 1 1 1 2 131 131
6 3 3 4 4 2 2 1 2 3 2 0 132 133
4 3 3 8 4 3 5 0 134
5 3 3 8 4 5 3 0 135
6 3 3 2 2 0 0 1 1 3 3 3 119 119
6 3 3 4 4 0 3 2 2 6 2 0 137 43
4 3 3 8 3 4 8 0 138
5 3 3 8 3 8 4 0 139
6 3 8 3 3 4 3 5 8 0 0 0 136 140
5 3 8 6 7 13 0 0 141
4 3 6 8 7 13 0 0 142
7 6 7 6 8 13 143
5 3 3 4 2 2 2 2 133
6 3 4 3 3 2 2 2 2 2 2 0 144 144
5 3 4 6 4 4 4 0 145
6 3 6 4 4 4 4 4 4 0 0 0 146 146
4 3 6 8 8 8 0 0 147
7 6 8 6 8 8 148
7 7 4 4 4 4 22
5 3 4 7 5 8 0 0 54
4 3 7 4 5 8 0 0 149
7 7 5 7 4 8 150
6 1 3 2 2 0 1 4 2 0 0 0 58 59
4 1 3 4 1 6 0 0 151
5 3 1 4 1 0 6 0 152
6 3 4 1 1 1 1 0 0 0 0 5 153 153
6 3 4 1 2 1 2 0 0 0 0 4 153 154
6 3 4 2 2 2 2 0 0 0 0 3 154 154
6 3 4 3 4 3 4 0 0 0 0 0 155 156
5 3 4 7 7 0 0 0 157
4 3 7 4 7 0 0 0 158
7 7 7 7 4 0 159
4 3 3 1 0 0 2 3 93
6 3 3 1 2 0 0 2 1 0 3 3 160 119
6 3 3 3 4 0 3 3 2 3 2 0 161 43
5 3 3 7 3 5 5 0 162
5 3 3 4 2 1 3 2 132
6 2 3 2 2 1 0 0 3 1 0 2 87 116
4 2 3 4 1 3 1 2 165
5 3 2 4 1 1 3 2 166
6 3 4 2 2 1 2 1 2 2 0 1 167 20
5 3 4 4 3 3 2 1 168
6 3 4 3 4 2 3 1 3 2 1 0 164 169
5 3 4 7 5 4 3 0 170
6 3 7 3 4 3 5 5 4 0 0 0 163 171
4 3 7 7 8 9 0 0 172
7 7 8 7 7 9 173
5 1 3 2 0 4 0 1 58
4 1 2 3 0 4 1 0 174
5 2 1 3 0 1 4 0 175
6 2 3 1 1 0 0 1 1 0 0 4 176 176
5 2 3 2 0 2 0 4 177
4 2 2 3 0 2 4 0 178
5 2 2 3 0 4 2 0 179
6 2 3 2 2 0 1 4 1 0 1 1 180 17
6 2 3 3 4 1 1 3 5 1 1 0 129 181
4 2 3 7 2 8 2 0 182
5 3 2 7 2 2 8 0 183
6 3 3 3 4 0 3 2 1 4 3 0 94 120
5 3 3 7 3 3 7 0 185
6 3 7 2 3 2 3 2 3 0 0 5 184 186
6 3 7 5 5 5 5 5 5 0 0 0 187 187
4 3 7 10 10 10 0 0 188
7 7 10 7 10 10 189
6 3 3 2 2 1 1 0 0 2 2 2 128 128
6 3 3 4 4 2 2 0 0 4 4 0 190 190
4 3 3 8 4 0 8 0 191
5 3 3 8 4 8 0 0 192
4 3 8 3 4 8 0 0 193
7 8 4 8 3 8 194
7 8 5 5 3 0 86
4 3 8 6 7 13 0 0 141
7 8 7 8 6 13 195
5 3 6 8 8 8 0 0 147
4 3 8 6 8 8 0 0 196
7 8 8 8 6 8 197
6 2 3 2 2 0 2 3 0 0 0 1 116 39
4 2 3 4 2 3 0 1 198
5 3 2 4 2 0 3 1 199
6 2 3 2 2 0 0 1 4 2 0 2 32 180
4 2 3 4 0 5 2 2 201
5 3 2 4 0 2 5 2 202
6 3 4 2 2 2 0 0 2 1 2 3 200 203
6 2 3 2 3 1 1 0 3 1 0 1 87 126
4 2 3 5 2 3 1 1 205
5 3 2 5 2 1 3 1 206
6 2 3 2 3 1 0 1 3 1 2 1 17 33
4 2 3 5 1 4 3 1 208
5 3 2 5 1 3 4 1 209
6 3 5 2 2 2 1 1 3 1 1 2 207 210
5 3 5 4 3 4 2 2 211
6 3 4 4 5 2 3 2 4 3 2 0 204 212
5 3 4 9 5 6 5 0 213
6 3 9 4 4 5 5 6 6 0 0 0 214 214
5 3 9 8 10 12 0 0 215
4 3 8 9 10 12 0 0 216
7 8 10 8 9 12 217
6 3 3 4 4 2 2 0 1 4 3 0 190 132
5 3 3 8 4 1 7 0 218
5 3 3 8 3 4 8 0 138
6 3 8 3 3 4 3 1 4 0 0 4 219 220
6 3 8 3 6 4 7 1 5 0 0 0 219 221
4 3 8 9 11 6 0 0 222
7 8 11 8 9 6 223
7 9 4 6 5 14 107
7 9 5 6 5 10 125
5 3 5 9 7 10 0 0 104
4 3 9 5 7 10 0 0 224
7 9 7 9 5 10 225
7 9 8 6 8 8 148
4 3 9 8 10 12 0 0 215
7 9 10 9 8 12 226
5 3 8 9 11 6 0 0 222
4 3 9 8 11 6 0 0 227
7 9 11 9 8 6 228
6 2 3 2 2 0 0 3 3 0 0 3 116 116
4 2 3 4 0 6 0 3 229
5 3 2 4 0 0 6 3 230
4 2 3 4 1 5 1 1 181
5 3 2 4 1 1 5 1 232
6 3 4 2 2 0 1 0 1 3 1 5 231 233
5 3 4 4 1 1 4 5 234
6 3 4 2 3 2 2 0 1 1 2 1 200 164
6 3 4 4 5 1 4 1 1 5 3 0 235 236
5 3 4 9 5 2 8 0 237
6 2 3 3 4 1 1 3 3 0 1 1 126 165
4 2 3 7 2 6 1 1 239
5 3 2 7 2 1 6 1 240
6 3 7 2 2 2 2 1 1 1 1 4 241 241
6 3 3 3 4 0 2 2 1 3 3 2 95 132
5 3 3 7 2 3 6 2 243
6 3 7 2 3 2 2 1 3 1 2 4 241 244
6 3 7 4 5 4 4 2 4 2 3 0 242 245
5 3 7 9 8 6 5 0 246
6 3 9 4 7 5 8 2 6 0 0 0 238 247
4 3 9 11 13 8 0 0 248
7 9 13 9 11 8 249
7 10 4 4 4 4 22
7 10 5 7 4 8 150
7 10 7 7 4 0 159
7 10 8 7 7 9 173
5 3 7 10 10 10 0 0 188
4 3 10 7 10 10 0 0 250
7 10 10 10 7 10 251
6 3 4 2 3 0 2 2 1 2 2 3 203 164
6 3 4 5 5 2 3 3 4 4 2 0 252 212
5 3 4 10 5 7 6 0 253
4 3 3 3 3 0 2 0 100
6 3 3 2 3 0 3 1 2 3 0 0 119 255
6 3 3 2 3 0 0 2 3 2 3 3 35 161
6 3 3 5 5 3 0 3 5 3 5 0 256 257
5 3 3 10 3 8 8 0 258
6 3 10 3 3 3 3 8 8 0 0 5 259 259
6 3 10 4 6 5 6 7 16 0 0 0 254 260
4 3 10 10 11 23 0 0 261
7 10 11 10 10 23 262
6 2 3 2 3 0 1 4 3 0 1 1 180 129
6 2 3 5 5 1 1 7 4 1 3 0 263 208
4 2 3 10 2 11 4 0 264
5 3 2 10 2 4 11 0 265
6 3 10 2 2 2 2 4 4 0 0 9 266 266
6 3 3 2 4 1 2 0 0 2 4 1 128 190
5 3 3 6 3 0 6 1 268
6 3 4 2 4 2 1 0 1 1 5 2 200 235
5 3 4 6 3 1 6 2 270
6 3 6 3 4 3 3 0 1 1 2 3 269 271
6 3 6 3 7 3 6 0 1 1 3 0 269 272
5 3 6 10 9 1 4 0 273
6 3 10 4 6 4 9 8 1 0 0 0 267 274
4 3 10 10 13 9 0 0 275
7 10 13 10 10 9 276
6 2 3 2 3 0 1 3 3 0 0 2 116 126
4 2 3 5 1 6 0 2 277
5 3 2 5 1 0 6 2 278
6 3 5 2 2 1 1 0 0 2 2 5 279 279
6 2 3 3 3 1 1 3 3 0 0 1 126 126
4 2 3 6 2 6 0 1 281
5 3 2 6 2 0 6 1 282
6 3 3 2 4 1 2 0 1 2 3 1 128 132
5 3 3 6 3 1 5 1 284
6 3 6 2 3 2 3 0 1 1 1 3 283 285
5 3 6 5 5 1 2 3 286
6 3 5 4 6 2 5 0 1 4 3 0 280 287
5 3 5 10 7 1 7 0 288
6 3 10 5 5 7 7 1 1 0 0 0 289 289
4 3 10 10 14 2 0 0 290
7 10 14 10 10 2 291
7 11 4 8 3 8 194
7 11 5 5 3 0 86
7 11 7 8 6 13 195
7 11 8 8 6 8 197
6 2 3 2 3 1 0 0 3 1 1 2 87 117
4 2 3 5 1 3 2 2 292
5 3 2 5 1 2 3 2 293
6 1 1 1 1 0 0 0 0 1 1 0 1 1
6 1 1 2 2 0 0 0 1 2 1 0 295 3
5 1 1 4 0 1 3 0 296
6 1 4 1 1 0 0 1 1 0 0 3 297 297
6 1 4 1 2 0 0 1 2 0 0 3 297 298
5 1 4 3 0 3 0 3 299
4 1 3 4 0 3 3 0 300
5 3 1 4 0 3 3 0 301
4 2 3 4 1 2 3 1 108
5 3 2 4 1 3 2 1 303
6 3 4 1 2 0 1 3 3 0 1 2 302 304
5 3 4 3 1 6 1 2 305
4 3 3 4 1 6 2 1 306
5 3 3 4 1 2 6 1 307
6 3 4 2 3 2 1 0 2 0 1 4 154 308
5 3 4 5 3 2 1 4 309
6 3 5 2 4 1 3 2 2 2 4 0 294 310
5 3 5 6 4 4 6 0 311
6 3 3 1 2 0 0 0 1 2 3 3 93 119
6 3 3 3 3 3 0 0 1 2 5 0 100 313
5 3 3 6 3 1 7 0 314
6 3 6 3 3 3 3 1 1 0 0 4 315 315
6 3 6 5 6 4 6 4 2 0 0 0 312 316
5 3 6 11 10 6 0 0 317
4 3 11 6 10 6 0 0 318
7 11 10 11 6 6 319
6 1 3 3 3 0 1 6 4 0 0 0 64 60
4 1 3 6 1 10 0 0 320
5 3 1 6 1 0 10 0 321
6 3 6 1 1 1 1 0 0 0 0 9 322 322
6 3 6 1 2 1 2 0 0 0 0 8 322 323
6 3 6 2 3 2 3 0 0 0 0 6 323 324
6 3 6 3 3 3 3 0 0 0 0 5 324 324
6 3 6 5 6 5 6 0 0 0 0 0 325 326
5 3 6 11 11 0 0 0 327
4 3 11 6 11 0 0 0 328
7 11 11 11 6 0 329
5 3 9 11 13 8 0 0 248
4 3 11 9 13 8 0 0 330
7 11 13 11 9 8 331
6 3 3 2 3 0 0 2 2 2 4 3 35 94
6 3 3 2 4 0 3 1 2 3 2 0 119 43
6 3 3 5 6 0 3 4 3 6 5 0 332 333
5 3 3 11 3 7 11 0 334
6 3 3 2 3 1 0 0 2 2 3 3 128 95
6 3 3 5 6 1 3 2 1 5 5 0 336 284
5 3 3 11 4 3 10 0 337
6 3 11 3 3 3 4 7 3 0 0 7 335 338
6 3 11 6 6 7 7 10 10 0 0 0 339 339
4 3 11 12 14 20 0 0 340
7 11 14 11 12 20 341
6 3 4 2 4 0 1 0 1 3 4 5 231 234
5 3 4 6 1 1 7 5 342
6 3 6 2 4 2 1 0 1 1 5 5 283 343
6 3 6 5 6 5 3 1 1 2 6 0 286 344
5 3 6 11 8 2 8 0 345
6 3 11 6 6 8 8 2 2 0 0 0 346 346
4 3 11 12 16 4 0 0 347
7 11 16 11 12 4 348
7 12 4 6 5 14 107
7 12 5 6 5 10 125
7 12 7 9 5 10 225
6 3 3 2 3 0 3 1 0 3 2 0 119 100
5 3 3 5 3 1 5 0 349
6 2 3 1 2 0 1 0 0 1 1 2 114 87
4 2 3 3 1 0 2 2 351
5 3 2 3 1 2 0 2 352
5 3 3 3 0 1 5 3 313
4 3 3 3 0 1 3 5 354
5 3 3 3 0 3 1 5 355
6 3 3 2 3 1 0 2 3 2 5 0 353 356
5 3 3 5 1 5 7 0 357
6 3 5 3 3 3 1 1 5 0 0 4 350 358
6 3 5 6 6 4 4 6 6 0 0 0 359 359
5 3 5 12 8 12 0 0 360
4 3 12 5 8 12 0 0 361
7 12 8 12 5 12 362
7 12 10 9 8 12 226
7 12 11 9 8 6 228
7 12 13 9 11 8 249
5 3 11 12 14 20 0 0 340
4 3 12 11 14 20 0 0 363
7 12 14 12 11 20 364
5 3 11 12 16 4 0 0 347
4 3 12 11 16 4 0 0 365
7 12 16 12 11 4 366
6 3 3 2 5 1 1 0 2 2 5 2 128 336
6 3 3 7 7 2 2 2 3 7 6 0 367 243
5 3 3 14 4 5 13 0 368
6 3 14 3 3 4 4 5 5 0 0 9 369 369
6 2 3 2 3 0 0 3 3 0 1 3 116 117
4 2 3 5 0 6 1 3 371
5 3 2 5 0 1 6 3 372
5 3 3 4 2 0 4 2 190
6 3 4 2 3 1 2 1 0 1 2 3 233 374
5 3 4 5 3 1 3 3 375
6 3 5 2 4 0 3 1 1 3 3 3 373 376
5 3 5 6 3 2 6 3 377
6 3 6 4 5 3 3 1 2 2 3 3 271 378
6 3 6 5 9 3 6 2 3 3 5 0 378 379
5 3 6 14 9 5 8 0 380
6 3 14 6 6 8 9 10 5 0 0 0 370 381
5 3 14 12 17 15 0 0 382
4 3 12 14 17 15 0 0 383
7 12 17 12 14 15 384"

#print axioms rows3
def keys4 : List (Nat × Nat) := [(12, 23), (12, 21), (12, 19), (12, 17), (12, 15), (12, 13), (12, 11), (12, 9), (12, 7), (12, 5), (11, 21), (11, 19), (11, 17), (11, 15), (11, 13), (11, 11), (11, 9), (11, 7), (11, 5), (10, 19), (10, 17), (10, 15), (10, 13), (10, 11), (10, 9), (10, 7), (10, 5), (9, 17), (9, 15), (9, 13), (9, 11), (9, 9), (9, 7), (9, 5), (8, 15), (8, 13), (8, 11), (8, 9), (8, 7), (8, 5), (7, 13), (7, 11), (7, 9), (7, 7), (7, 5), (6, 11), (6, 9), (6, 7), (6, 5), (5, 9), (5, 7), (5, 5), (4, 7), (4, 5)]
theorem rows4 : Rows 4 keys4 := by
  low_rows_35 4 "1
5 1 1 1 0 0 0 1 0
4 1 1 1 0 0 1 0 1
6 1 1 1 1 0 0 0 1 1 0 0 1 2
5 1 1 2 0 1 1 0 3
6 1 2 1 1 0 0 1 1 0 0 1 4 4
4 1 2 2 0 2 0 1 5
5 2 1 2 0 0 2 1 6
4 2 2 1 0 0 1 2 7
6 2 2 1 1 0 0 0 1 1 0 2 7 8
0
6 1 1 1 1 0 1 0 0 0 0 0 0 10
5 1 1 2 1 0 0 0 11
6 1 2 1 1 1 0 0 1 0 0 0 12 4
4 1 2 2 1 1 0 0 13
5 2 1 2 1 0 1 0 14
6 2 2 1 1 1 0 0 0 0 1 1 15 7
6 2 2 2 2 0 1 1 0 1 1 1 9 16
5 2 2 4 1 1 2 1 17
4 2 2 2 1 0 1 1 16
6 2 2 2 2 1 1 1 0 0 1 0 19 16
5 2 2 4 2 1 1 0 20
6 2 4 2 2 1 2 1 1 1 0 0 18 21
5 2 4 4 3 2 1 0 22
4 2 4 4 3 2 0 1 23
5 4 2 4 3 0 2 1 24
6 1 1 1 1 0 0 0 0 1 1 0 1 1
5 1 1 2 0 0 2 0 26
6 1 2 1 1 0 0 0 0 0 0 2 27 27
4 1 2 2 0 0 0 2 28
5 2 1 2 0 0 0 2 29
3
6 2 2 1 3 0 0 0 3 2 3 0 30 31
4 2 2 4 0 3 5 0 32
5 2 2 4 0 5 3 0 33
6 2 4 2 2 0 0 5 5 0 0 3 34 34
4 2 4 4 0 10 0 3 35
5 4 2 4 0 0 10 3 36
6 1 2 2 2 0 1 2 1 0 0 0 5 13
5 1 2 4 1 3 0 0 38
6 1 1 2 2 0 0 0 1 2 1 0 26 3
4 1 1 4 0 1 3 0 40
5 1 1 4 0 3 1 0 41
6 1 4 1 1 0 0 3 3 0 0 1 42 42
6 1 4 2 2 1 0 3 6 0 0 0 39 43
4 1 4 4 1 9 0 0 44
5 4 1 4 1 0 9 0 45
6 4 4 1 1 1 1 0 0 0 0 8 46 46
6 4 4 2 2 0 2 0 0 3 0 8 37 47
5 4 4 4 2 0 3 8 48
6 4 4 2 4 3 2 0 0 1 8 0 25 49
7 4 5 4 6 9 50
5 2 2 2 1 1 0 1 19
5 2 2 2 0 1 1 2 9
6 2 2 2 2 1 0 1 1 1 2 0 51 52
4 2 2 4 1 2 3 0 53
5 2 2 4 1 3 2 0 54
6 2 4 2 2 2 1 1 3 0 0 0 21 55
4 2 4 4 3 4 0 0 56
5 4 2 4 3 0 4 0 57
6 2 4 2 2 1 1 1 1 1 1 1 18 18
5 2 4 4 2 2 2 1 59
4 2 4 4 2 2 1 2 60
5 4 2 4 2 1 2 2 61
4 4 4 2 2 1 2 2 62
6 4 4 2 2 2 2 1 2 2 1 0 62 63
5 4 4 4 4 3 3 0 64
4 4 4 4 4 3 0 3 65
6 4 4 2 4 3 4 0 0 0 3 0 58 66
7 4 7 4 6 3 67
6 1 1 1 2 0 0 0 1 1 1 0 1 3
4 1 1 3 0 1 2 0 68
5 1 1 3 0 2 1 0 69
6 1 3 1 1 0 0 2 2 0 0 1 70 70
6 1 2 1 2 0 1 1 1 0 0 0 4 13
5 1 2 3 1 2 0 0 72
6 1 3 1 2 0 1 2 2 0 0 0 70 73
6 1 3 2 3 0 1 4 4 0 0 0 71 74
4 1 3 5 1 8 0 0 75
5 3 1 5 1 0 8 0 76
6 3 5 1 1 1 1 0 0 0 0 7 77 77
6 2 2 1 2 0 1 0 0 1 1 1 7 16
4 2 2 3 1 0 2 1 79
5 2 2 3 1 2 0 1 80
6 1 3 1 2 0 0 2 4 0 0 1 70 71
4 1 3 3 0 6 0 1 82
5 3 1 3 0 0 6 1 83
4 3 3 1 0 0 1 6 84
6 3 3 1 1 0 0 0 1 1 0 6 84 85
5 3 3 2 0 1 1 6 86
4 3 2 3 0 1 6 1 87
6 2 3 2 3 1 0 2 6 1 1 0 81 88
4 2 3 5 1 8 2 0 89
5 3 2 5 1 2 8 0 90
6 3 5 2 2 2 1 0 2 0 0 6 78 91
5 3 5 4 3 2 0 6 92
4 3 4 5 3 2 6 0 93
5 4 3 5 3 6 2 0 94
4 1 1 2 0 0 2 0 26
5 1 1 2 0 2 0 0 96
6 1 2 1 1 0 0 2 2 0 0 0 97 97
4 1 2 2 0 4 0 0 98
5 2 1 2 0 0 4 0 99
6 2 2 1 1 0 0 0 0 0 0 4 100 100
5 2 2 2 0 0 0 4 101
6 2 2 2 3 0 0 0 3 4 3 0 102 31
4 2 2 5 0 3 7 0 103
5 2 2 5 0 7 3 0 104
6 2 5 2 2 0 0 7 7 0 0 3 105 105
6 2 5 2 4 0 0 7 14 0 0 3 105 106
4 2 5 6 0 21 0 3 107
5 5 2 6 0 0 21 3 108
5 1 3 5 1 8 0 0 75
6 1 1 2 3 0 0 0 1 2 2 0 26 68
4 1 1 5 0 1 4 0 111
5 1 1 5 0 4 1 0 112
6 1 5 1 1 0 0 4 4 0 0 1 113 113
6 1 5 1 2 0 0 4 8 0 0 1 113 114
6 1 5 3 3 1 0 8 12 0 0 0 110 115
4 1 5 6 1 20 0 0 116
5 5 1 6 1 0 20 0 117
6 5 6 1 1 1 1 0 0 0 0 19 118 118
6 5 6 2 2 0 2 0 0 3 0 19 109 119
5 5 6 4 2 0 3 19 120
4 5 4 6 2 0 19 3 121
6 4 5 3 6 3 2 6 19 0 0 0 95 122
4 4 5 9 5 25 0 0 123
7 5 5 5 9 25 124
4 2 2 4 1 1 2 1 17
5 2 2 4 1 2 1 1 125
5 2 2 3 1 0 2 1 79
5 2 2 3 0 3 3 0 31
6 2 3 2 2 1 0 0 3 1 0 2 127 128
5 2 3 4 1 3 1 2 129
6 2 4 2 3 1 1 2 3 1 2 0 126 130
4 2 4 5 2 5 3 0 131
5 4 2 5 2 3 5 0 132
4 1 2 3 1 2 0 0 72
5 2 1 3 1 0 2 0 134
6 2 3 1 1 1 1 0 0 0 0 1 135 135
6 2 3 1 2 1 0 0 3 0 0 2 135 128
6 2 3 2 3 2 1 0 3 0 0 0 136 137
4 2 3 5 3 3 0 0 138
5 3 2 5 3 0 3 0 139
6 2 2 1 2 0 1 0 1 1 0 1 7 19
5 2 2 3 1 1 1 1 141
5 1 1 3 0 1 2 0 68
6 1 3 1 1 0 0 1 1 0 0 2 143 143
5 1 3 2 0 2 0 2 144
4 1 2 3 0 2 2 0 145
5 2 1 3 0 2 2 0 146
6 2 3 1 2 0 1 2 1 0 1 1 147 142
6 2 3 2 3 1 1 1 3 1 1 0 142 148
4 2 3 5 2 4 2 0 149
5 3 2 5 2 2 4 0 150
6 3 5 2 2 3 2 0 2 0 0 1 140 151
5 3 5 4 5 2 0 1 152
4 3 4 5 5 2 1 0 153
5 4 3 5 5 1 2 0 154
6 4 5 2 3 2 5 3 1 0 0 0 133 155
4 4 5 5 7 4 0 0 156
7 5 7 5 5 4 157
5 1 3 2 0 4 0 1 71
4 1 2 3 0 4 1 0 158
5 2 1 3 0 1 4 0 159
6 2 3 1 1 0 0 1 1 0 0 4 160 160
5 2 3 2 0 2 0 4 161
4 2 2 3 0 2 4 0 162
5 2 2 3 0 4 2 0 163
6 2 3 2 2 0 1 4 1 0 1 1 164 142
5 2 3 4 1 5 1 1 165
6 2 4 2 3 1 1 2 5 1 1 0 126 166
4 2 4 5 2 7 2 0 167
5 4 2 5 2 2 7 0 168
6 4 5 2 2 2 2 2 2 0 0 5 169 169
6 2 2 1 2 0 0 0 1 1 1 2 7 9
4 2 2 3 0 1 2 2 171
5 2 2 3 0 2 1 2 172
5 2 3 3 1 3 0 2 137
6 2 3 2 3 0 1 2 3 2 2 0 173 174
4 2 3 5 1 5 4 0 175
5 3 2 5 1 4 5 0 176
6 3 5 2 2 2 1 2 4 0 0 3 151 177
5 3 5 4 3 6 0 3 178
4 3 4 5 3 6 3 0 179
5 4 3 5 3 3 6 0 180
6 4 5 2 3 2 3 2 3 0 0 4 169 181
6 4 5 4 5 4 5 4 5 0 0 0 170 182
4 4 5 9 9 9 0 0 183
7 5 9 5 9 9 184
4 4 4 6 5 0 9 0 50
5 4 4 6 5 9 0 0 185
4 4 6 4 5 9 0 0 186
7 6 5 6 4 9 187
4 4 4 6 7 0 3 0 67
5 4 4 6 7 3 0 0 188
4 4 6 4 7 3 0 0 189
7 6 7 6 4 3 190
6 2 2 3 3 1 1 1 1 1 1 0 141 141
5 2 2 6 2 2 2 0 191
6 2 2 2 4 0 1 1 2 2 3 0 52 53
4 2 2 6 1 3 5 0 193
5 2 2 6 1 5 3 0 194
6 2 6 2 2 2 1 2 5 0 0 1 192 195
5 2 6 4 3 7 0 1 196
4 2 4 6 3 7 1 0 197
5 4 2 6 3 1 7 0 198
4 2 2 2 0 1 2 1 52
6 2 2 2 4 0 1 2 2 1 3 0 200 53
5 2 2 6 1 4 4 0 201
6 2 6 2 2 1 1 4 4 0 0 3 202 202
5 2 6 4 2 8 0 3 203
4 2 4 6 2 8 3 0 204
5 4 2 6 2 3 8 0 205
6 4 6 2 2 3 2 1 3 0 0 5 199 206
5 4 6 4 5 4 0 5 207
4 4 4 6 5 4 5 0 208
5 4 4 6 5 5 4 0 209
4 2 3 4 1 5 1 1 165
5 3 2 4 1 1 5 1 211
6 3 4 2 2 1 1 1 1 1 1 4 212 212
4 3 4 4 2 2 2 4 213
5 4 3 4 2 2 2 4 214
6 2 3 2 2 0 2 3 0 0 0 1 128 136
4 2 3 4 2 3 0 1 216
5 3 2 4 2 0 3 1 217
5 2 2 3 0 1 2 2 171
6 2 3 2 2 0 0 1 4 2 0 2 219 164
4 2 3 4 0 5 2 2 220
5 3 2 4 0 2 5 2 221
6 3 4 2 2 2 0 0 2 1 2 3 218 222
4 3 4 4 2 2 3 3 223
5 4 3 4 2 3 2 3 224
6 4 4 3 3 2 2 2 3 4 3 0 215 225
4 4 4 6 4 5 7 0 226
5 4 4 6 4 7 5 0 227
6 4 6 4 4 5 4 5 7 0 0 0 210 228
4 4 6 8 9 12 0 0 229
7 6 9 6 8 12 230
6 2 2 3 3 1 1 0 1 2 1 0 79 141
5 2 2 6 2 1 3 0 231
6 2 6 2 2 2 1 1 4 0 0 2 232 202
5 2 6 4 3 5 0 2 233
4 2 4 6 3 5 2 0 234
5 4 2 6 3 2 5 0 235
6 2 4 3 3 1 1 3 3 2 2 0 130 130
4 2 4 6 2 6 4 0 237
5 4 2 6 2 4 6 0 238
6 4 6 2 2 3 2 2 4 0 0 3 236 239
5 4 6 4 5 6 0 3 240
4 4 4 6 5 6 3 0 241
5 4 4 6 5 3 6 0 242
6 1 2 1 2 0 0 1 2 0 0 1 4 5
4 1 2 3 0 3 0 1 244
5 2 1 3 0 0 3 1 245
6 2 3 1 1 0 0 0 0 1 1 3 246 246
6 2 3 2 2 0 0 0 3 2 0 3 247 128
4 2 3 4 0 3 2 3 248
5 3 2 4 0 2 3 3 249
6 2 3 2 2 1 2 0 0 1 0 0 127 136
4 2 3 4 3 0 1 0 251
5 3 2 4 3 1 0 0 252
6 3 4 2 2 0 3 2 1 3 0 0 250 253
5 3 4 4 3 3 3 0 254
4 3 4 4 3 3 0 3 255
5 4 3 4 3 0 3 3 256
4 2 3 4 1 3 1 2 129
5 3 2 4 1 1 3 2 258
6 2 3 2 2 1 1 1 1 1 1 0 142 142
4 2 3 4 2 2 2 0 260
5 3 2 4 2 2 2 0 261
6 3 4 2 2 1 2 1 2 2 0 1 259 262
5 3 4 4 3 3 2 1 263
4 3 4 4 3 3 1 2 264
5 4 3 4 3 1 3 2 265
6 4 4 3 3 3 3 0 1 3 2 0 257 266
5 4 4 6 6 1 5 0 267
6 4 6 4 4 5 6 3 1 0 0 0 243 268
4 4 6 8 11 4 0 0 269
7 6 11 6 8 4 270
6 1 3 2 3 0 0 4 6 0 0 1 71 82
5 1 3 5 0 10 0 1 271
5 1 2 3 0 3 0 1 244
6 1 1 1 2 0 0 0 0 1 2 0 1 26
4 1 1 3 0 0 3 0 274
5 1 1 3 0 3 0 0 275
6 1 3 1 1 0 0 3 3 0 0 0 276 276
6 1 3 2 2 0 0 3 6 1 0 0 273 277
5 1 3 4 0 9 1 0 278
6 1 4 2 3 0 0 6 9 0 0 1 43 279
5 1 4 5 0 15 0 1 280
6 1 5 3 4 0 0 10 15 1 1 0 272 281
4 1 5 7 0 25 2 0 282
5 5 1 7 0 2 25 0 283
6 1 2 2 3 0 1 2 2 0 0 0 5 72
5 1 2 5 1 4 0 0 285
6 1 5 2 2 1 0 4 8 0 0 0 286 114
6 1 5 3 4 0 1 12 12 0 0 0 115 287
4 1 5 7 1 24 0 0 288
5 5 1 7 1 0 24 0 289
6 5 7 1 1 0 1 2 0 0 0 24 284 290
6 5 7 1 1 1 1 0 0 0 0 23 290 290
6 5 7 2 2 1 2 2 0 0 0 22 291 292
5 5 7 4 3 2 0 22 293
4 5 4 7 3 2 22 0 294
5 4 5 7 3 22 2 0 295
6 1 1 3 4 0 0 0 1 3 3 0 274 40
5 1 1 7 0 1 6 0 297
6 1 7 1 1 0 0 1 1 0 0 6 298 298
5 1 7 2 0 2 0 6 299
4 1 2 7 0 2 6 0 300
5 2 1 7 0 6 2 0 301
6 2 7 1 1 0 0 6 6 0 0 2 302 302
6 1 3 1 2 0 0 3 6 0 0 0 276 277
6 1 3 3 4 0 0 9 9 0 1 0 304 278
4 1 3 7 0 18 1 0 305
5 3 1 7 0 1 18 0 306
6 3 7 1 1 0 0 1 1 0 0 18 307 307
5 3 7 2 0 2 0 18 308
4 3 2 7 0 2 18 0 309
5 2 3 7 0 18 2 0 310
6 2 7 2 3 0 0 12 18 0 0 2 303 311
5 5 7 2 2 0 0 23 292
4 5 2 7 2 0 23 0 313
5 2 5 7 2 23 0 0 314
6 2 7 5 5 0 2 30 23 0 0 0 312 315
4 2 7 10 2 53 0 0 316
5 7 2 10 2 0 53 0 317
5 1 1 3 0 0 3 0 274
6 1 3 1 1 0 0 0 0 0 0 3 319 319
5 1 3 2 0 0 0 3 320
4 1 2 3 0 0 3 0 321
5 2 1 3 0 3 0 0 322
6 2 3 1 1 0 0 3 3 0 0 0 323 323
5 2 3 2 0 6 0 0 324
4 2 2 3 0 6 0 0 325
6 2 2 3 4 0 0 0 3 6 5 0 326 32
4 2 2 7 0 3 11 0 327
5 2 2 7 0 11 3 0 328
6 2 7 2 2 0 0 11 11 0 0 3 329 329
6 2 7 2 4 0 0 11 22 0 0 3 329 330
6 2 7 4 6 0 0 22 33 0 0 3 330 331
4 2 7 10 0 55 0 3 332
5 7 2 10 0 0 55 3 333
6 7 10 2 2 2 0 0 0 0 3 53 318 334
5 7 10 4 2 0 3 53 335
4 7 4 10 2 0 53 3 336
6 4 7 5 10 3 2 22 53 0 0 0 296 337
4 4 7 15 5 75 0 0 338
7 7 5 7 15 75 339
6 3 3 1 1 0 0 0 0 1 1 6 84 84
6 3 3 2 2 0 0 0 1 2 1 6 340 86
5 3 3 4 0 1 3 6 341
6 3 4 3 4 0 3 1 3 6 3 0 342 254
4 3 4 7 3 4 9 0 343
5 4 3 7 3 9 4 0 344
6 1 3 2 2 0 1 4 2 0 0 0 71 73
4 1 3 4 1 6 0 0 346
5 3 1 4 1 0 6 0 347
6 3 4 1 1 1 1 0 0 0 0 5 348 348
5 1 1 4 0 1 3 0 40
6 1 4 1 1 0 0 1 1 0 0 3 350 350
5 1 4 2 0 2 0 3 351
4 1 2 4 0 2 3 0 352
5 2 1 4 0 3 2 0 353
6 2 2 2 2 0 0 1 1 2 2 1 52 52
4 2 2 4 0 2 4 1 355
5 2 2 4 0 4 2 1 356
6 2 4 1 2 0 0 3 4 0 1 2 354 357
5 2 4 3 0 7 1 2 358
4 2 3 4 0 7 2 1 359
5 3 2 4 0 2 7 1 360
6 3 4 2 2 2 0 0 2 0 1 5 349 361
4 3 4 4 2 2 1 5 362
5 4 3 4 2 1 2 5 363
6 2 4 1 1 0 0 3 3 0 0 2 354 354
6 2 4 2 2 1 0 2 6 1 0 1 126 365
4 2 4 4 1 8 1 1 366
5 4 2 4 1 1 8 1 367
6 4 4 2 2 1 1 1 1 1 1 7 368 368
5 4 4 4 2 2 2 7 369
6 4 4 3 4 2 2 1 2 5 7 0 364 370
4 4 4 7 4 3 12 0 371
5 4 4 7 4 12 3 0 372
6 4 7 3 4 3 4 9 12 0 0 0 345 373
4 4 7 7 7 21 0 0 374
7 7 7 7 7 21 375
4 2 3 3 1 3 0 2 137
5 3 2 3 1 0 3 2 376
4 2 3 3 1 3 1 1 148
5 3 2 3 1 1 3 1 378
6 3 3 2 2 1 1 0 1 2 1 2 377 379
5 3 3 4 2 1 3 2 380
6 3 4 3 4 2 3 1 3 2 1 0 381 264
4 3 4 7 5 4 3 0 382
5 4 3 7 5 3 4 0 383
6 2 2 2 2 0 0 1 1 1 1 2 9 9
5 2 2 4 0 2 2 2 385
6 2 4 2 2 0 1 2 2 2 1 1 386 126
6 2 4 3 4 1 1 3 4 2 3 0 130 387
4 2 4 7 2 7 5 0 388
5 4 2 7 2 5 7 0 389
6 4 7 2 2 2 2 5 5 0 0 5 390 390
6 4 7 3 4 5 4 3 10 0 0 0 384 391
4 4 7 7 9 13 0 0 392
7 7 9 7 7 13 393
6 2 4 2 2 0 1 4 2 1 1 1 357 126
6 2 4 3 4 1 1 3 6 2 2 0 130 394
4 2 4 7 2 9 4 0 395
5 4 2 7 2 4 9 0 396
6 2 3 2 2 0 1 2 2 2 1 0 173 81
4 2 3 4 1 4 3 0 398
5 3 2 4 1 3 4 0 399
6 2 3 1 2 0 0 2 1 0 2 2 147 219
4 2 3 3 0 3 2 2 401
5 3 2 3 0 2 3 2 402
6 2 3 1 2 1 2 0 0 0 0 0 135 136
4 2 3 3 3 0 0 0 404
5 3 2 3 3 0 0 0 405
6 3 3 2 2 0 3 2 0 2 0 0 403 406
5 3 3 4 3 2 2 0 407
6 3 4 2 3 1 3 3 2 0 0 1 400 408
4 3 4 5 4 5 0 1 409
5 4 3 5 4 0 5 1 410
6 2 4 2 2 1 1 2 2 1 1 0 126 126
5 2 4 4 2 4 2 0 412
4 2 4 4 2 4 0 2 413
5 4 2 4 2 0 4 2 414
6 4 4 2 3 2 3 0 1 2 2 1 415 266
5 4 4 5 5 1 4 1 416
6 4 5 3 4 4 5 0 1 1 1 0 411 417
5 4 5 7 9 1 2 0 418
6 4 7 2 5 2 9 4 1 0 0 0 397 419
4 4 7 7 11 5 0 0 420
7 7 11 7 7 5 421
6 2 2 3 4 1 1 0 1 2 2 0 79 17
5 2 2 7 2 1 4 0 422
6 2 3 2 2 1 0 1 1 1 2 1 142 219
6 2 3 3 4 1 1 3 2 1 3 0 148 424
5 2 3 7 2 5 4 0 425
6 2 7 2 3 2 2 1 5 0 0 2 423 426
5 2 7 5 4 6 0 2 427
4 2 5 7 4 6 2 0 428
5 5 2 7 4 2 6 0 429
6 2 3 1 2 0 0 0 3 1 0 3 246 128
6 2 3 2 3 1 0 0 3 1 1 2 127 431
5 2 3 5 1 3 2 2 432
6 2 2 2 3 0 1 1 1 1 1 1 9 141
5 2 2 5 1 2 2 1 434
6 2 5 2 2 1 1 2 2 1 1 1 435 435
6 2 5 3 4 1 2 3 4 2 2 0 433 436
4 2 5 7 3 7 4 0 437
5 5 2 7 3 4 7 0 438
6 5 7 2 2 4 3 2 4 0 0 3 430 439
5 5 7 4 7 6 0 3 440
4 5 4 7 7 6 3 0 441
5 4 5 7 7 3 6 0 442
6 3 4 2 4 1 2 1 2 1 2 3 212 213
4 3 4 6 3 3 3 3 444
5 4 3 6 3 3 3 3 445
5 2 4 4 1 6 2 1 394
4 2 4 4 1 6 1 2 447
5 4 2 4 1 1 6 2 448
6 4 4 2 2 1 1 1 1 2 2 5 449 449
6 4 4 2 4 1 2 1 2 2 4 4 449 450
4 4 4 6 3 3 6 4 451
5 4 4 6 3 6 3 4 452
6 4 6 3 4 3 3 3 6 3 4 0 446 453
5 4 6 7 6 9 7 0 454
6 4 7 5 6 7 6 3 9 0 0 0 443 455
4 4 7 11 13 12 0 0 456
7 7 13 7 11 12 457
7 8 5 4 6 9 50
7 8 7 4 6 3 67
5 4 6 8 9 12 0 0 229
4 4 8 6 9 12 0 0 458
7 8 9 8 6 12 459
5 4 6 8 11 4 0 0 269
4 4 8 6 11 4 0 0 460
7 8 11 8 6 4 461
6 2 2 2 2 0 0 2 1 1 2 1 200 52
5 2 2 4 0 3 3 1 462
6 2 4 2 2 1 0 1 3 1 1 2 18 463
4 2 4 4 1 4 2 2 464
5 4 2 4 1 2 4 2 465
5 2 4 4 1 4 3 1 387
4 2 4 4 1 4 1 3 467
5 4 2 4 1 1 4 3 468
6 4 4 2 2 1 1 2 1 2 3 3 466 469
5 4 4 4 2 3 5 3 470
6 2 2 3 3 1 0 1 1 1 2 1 141 171
4 2 2 6 1 2 3 1 472
5 2 2 6 1 3 2 1 473
6 2 6 2 2 1 1 3 3 1 1 1 474 474
5 2 6 4 2 6 2 1 475
4 2 4 6 2 6 1 2 476
5 4 2 6 2 1 6 2 477
6 4 6 2 2 3 2 2 1 0 2 3 236 478
5 4 6 4 5 3 2 3 479
6 4 4 4 6 2 5 3 3 3 3 0 471 480
5 4 4 10 7 6 6 0 481
6 2 4 2 2 1 1 3 1 0 1 1 55 18
4 2 4 4 2 4 1 1 483
5 4 2 4 2 1 4 1 484
6 2 3 2 2 0 0 2 2 2 2 1 173 173
4 2 3 4 0 4 4 1 486
5 3 2 4 0 4 4 1 487
6 3 4 2 2 0 1 4 1 1 2 3 488 259
4 3 4 4 1 5 3 3 489
5 4 3 4 1 3 5 3 490
6 4 4 2 3 2 1 1 3 1 3 3 485 491
6 2 4 2 3 0 1 2 3 2 2 1 386 130
4 2 4 5 1 5 4 1 493
5 4 2 5 1 4 5 1 494
5 2 5 4 2 4 2 1 436
4 2 4 5 2 4 1 2 496
5 4 2 5 2 1 4 2 497
6 4 5 2 2 1 2 4 1 1 2 3 495 498
5 4 5 4 3 5 3 3 499
4 4 4 5 3 5 3 3 500
6 4 4 5 5 3 3 4 3 4 5 0 492 501
4 4 4 10 6 7 9 0 502
5 4 4 10 6 9 7 0 503
6 4 10 4 4 7 6 6 9 0 0 0 482 504
5 4 10 8 13 15 0 0 505
4 4 8 10 13 15 0 0 506
7 8 13 8 10 15 507
6 2 4 2 2 1 1 3 3 0 0 1 55 55
6 2 4 4 4 2 1 6 6 0 1 0 508 447
4 2 4 8 3 12 1 0 509
5 4 2 8 3 1 12 0 510
6 4 8 2 2 3 3 1 1 0 0 9 511 511
4 2 3 4 1 2 3 1 424
5 3 2 4 1 3 2 1 513
6 3 4 2 2 1 1 3 3 1 1 1 514 514
5 3 4 4 2 6 2 1 515
4 3 4 4 2 6 1 2 516
5 4 3 4 2 1 6 2 517
6 3 4 2 2 1 1 3 3 0 0 3 400 400
4 3 4 4 2 6 0 3 519
5 4 3 4 2 0 6 3 520
6 4 4 3 3 2 2 1 0 2 3 4 518 521
5 4 4 6 4 1 5 4 522
6 2 4 2 4 1 1 1 4 1 2 1 18 464
4 2 4 6 2 5 3 1 524
5 4 2 6 2 3 5 1 525
5 2 3 4 2 2 2 0 260
5 2 3 4 1 2 3 1 424
6 2 4 3 3 2 1 2 2 0 1 1 527 528
4 2 4 6 3 4 1 1 529
5 4 2 6 3 1 4 1 530
6 4 6 2 2 2 3 3 1 1 1 2 526 531
5 4 6 4 5 4 2 2 532
4 4 4 6 5 4 2 2 533
5 4 4 6 5 2 4 2 534
6 4 6 4 4 4 5 1 2 4 2 0 523 535
5 4 6 8 9 3 6 0 536
6 4 8 4 6 6 9 2 3 0 0 0 512 537
4 4 8 10 15 5 0 0 538
7 8 15 8 10 5 539
5 4 5 9 5 25 0 0 123
4 4 9 5 5 25 0 0 540
7 9 5 9 5 25 541
7 9 7 5 5 4 157
5 4 5 9 9 9 0 0 183
4 4 9 5 9 9 0 0 542
7 9 9 9 5 9 543
6 2 4 4 5 1 1 4 5 3 4 0 387 493
4 2 4 9 2 9 7 0 544
5 4 2 9 2 7 9 0 545
6 4 9 2 2 2 2 7 7 0 0 7 546 546
5 2 2 4 0 2 4 1 355
6 2 4 2 2 0 0 2 2 1 1 4 548 548
4 2 4 4 0 4 2 4 549
5 4 2 4 0 2 4 4 550
6 4 4 2 3 0 2 2 3 4 3 2 551 225
4 4 4 5 2 5 7 2 552
5 4 4 5 2 7 5 2 553
6 2 3 2 3 1 1 0 3 1 0 1 127 137
4 2 3 5 2 3 1 1 555
5 3 2 5 2 1 3 1 556
6 2 3 2 3 1 0 1 3 1 2 1 142 401
4 2 3 5 1 4 3 1 558
5 3 2 5 1 3 4 1 559
6 3 5 2 2 2 1 1 3 1 1 2 557 560
5 3 5 4 3 4 2 2 561
4 3 4 5 3 4 2 2 562
5 4 3 5 3 2 4 2 563
6 4 5 2 3 2 3 3 2 0 2 2 133 564
6 4 5 4 5 2 5 7 5 2 2 0 554 565
5 4 5 9 7 12 4 0 566
6 4 9 4 5 4 7 14 12 0 0 0 547 567
4 4 9 9 11 26 0 0 568
7 9 11 9 9 26 569
6 2 4 2 3 0 1 4 3 1 2 1 357 130
6 2 4 4 5 1 1 4 7 3 3 0 387 570
4 2 4 9 2 11 6 0 571
5 4 2 9 2 6 11 0 572
6 4 9 2 2 2 2 6 6 0 0 9 573 573
5 2 3 2 0 0 2 3 247
4 2 2 3 0 0 3 2 575
5 2 2 3 0 3 0 2 576
6 2 3 2 2 0 0 3 3 2 2 0 577 577
4 2 3 4 0 6 4 0 578
5 3 2 4 0 4 6 0 579
6 3 4 2 2 0 1 4 1 0 1 5 580 212
4 3 4 4 1 5 1 5 581
5 4 3 4 1 1 5 5 582
6 4 4 2 3 2 1 1 1 1 5 3 485 583
5 4 4 5 3 2 6 3 584
6 2 2 2 3 1 0 0 1 1 2 1 16 171
5 2 2 5 1 1 3 1 586
5 2 3 5 2 4 2 0 149
6 2 5 2 3 1 2 1 4 1 0 1 587 588
4 2 5 5 3 5 1 1 589
5 5 2 5 3 1 5 1 590
5 2 3 5 2 3 1 1 555
6 2 5 2 3 1 2 2 3 1 1 0 435 592
5 2 5 5 3 5 2 0 593
4 2 5 5 3 5 0 2 594
5 5 2 5 3 0 5 2 595
6 5 5 2 2 3 3 1 0 1 2 2 591 596
5 5 5 4 6 1 3 2 597
4 5 4 5 6 1 2 3 598
6 4 5 4 5 3 6 2 2 3 1 0 585 599
5 4 5 9 9 4 4 0 600
6 4 9 4 5 4 9 12 4 0 0 0 574 601
4 4 9 9 13 16 0 0 602
7 9 13 9 9 16 603
5 1 1 5 0 1 4 0 111
6 1 5 1 1 0 0 1 1 0 0 4 604 604
6 1 5 1 2 0 0 1 2 0 0 4 604 605
5 1 5 3 0 3 0 4 606
4 1 3 5 0 3 4 0 607
5 3 1 5 0 4 3 0 608
4 1 3 3 1 4 0 0 74
5 3 1 3 1 0 4 0 610
6 1 3 2 2 0 0 2 2 0 0 2 144 144
4 1 3 4 0 4 0 2 612
5 3 1 4 0 0 4 2 613
6 3 4 1 2 0 1 0 1 2 2 3 614 259
5 3 4 3 1 1 4 3 615
6 3 3 1 4 1 1 0 1 0 3 3 611 616
4 3 3 5 2 1 3 3 617
5 3 3 5 2 3 1 3 618
6 3 5 1 3 0 2 4 3 0 3 1 609 619
5 3 5 4 2 7 3 1 620
6 3 4 4 5 3 2 3 7 1 1 0 264 621
4 3 4 9 5 10 2 0 622
5 4 3 9 5 2 10 0 623
6 4 9 3 3 5 5 2 2 0 0 5 624 624
6 4 9 3 6 5 10 2 4 0 0 0 624 625
4 4 9 9 15 6 0 0 626
7 9 15 9 9 6 627
6 4 4 3 3 2 2 1 1 2 2 4 518 518
6 4 4 2 2 1 1 1 1 3 3 3 469 469
5 4 4 4 2 2 6 3 629
6 4 4 3 4 2 2 1 2 2 3 4 518 630
6 4 4 6 7 4 4 2 3 4 5 0 628 631
5 4 4 13 8 5 9 0 632
6 3 4 2 4 1 2 3 2 0 3 2 400 223
4 3 4 6 3 5 3 2 634
5 4 3 6 3 3 5 2 635
6 4 6 2 3 2 3 1 3 2 2 3 478 636
5 4 6 5 5 4 4 3 637
5 2 3 3 0 3 1 3 431
6 2 3 2 3 0 0 2 3 2 3 1 173 639
4 2 3 5 0 5 5 1 640
5 3 2 5 0 5 5 1 641
6 3 5 2 2 0 1 5 3 1 1 4 642 560
5 3 5 4 1 8 2 4 643
4 3 4 5 1 8 4 2 644
5 4 3 5 1 4 8 2 645
6 4 5 3 4 1 3 4 2 2 3 5 646 585
6 4 5 6 7 5 4 4 6 3 5 0 638 647
5 4 5 13 9 10 8 0 648
6 4 13 4 5 8 9 5 10 0 0 0 633 649
5 4 13 9 17 15 0 0 650
4 4 9 13 17 15 0 0 651
7 9 17 9 13 15 652
7 10 5 6 4 9 187
7 10 7 6 4 3 190
6 1 4 2 2 0 0 2 2 0 0 3 351 351
4 1 4 4 0 4 0 3 653
5 4 1 4 0 0 4 3 654
6 3 4 2 2 2 2 0 0 1 1 1 218 218
5 3 4 4 4 0 2 1 656
4 3 4 4 4 0 1 2 657
5 4 3 4 4 1 0 2 658
6 4 4 1 3 0 4 0 1 3 2 0 655 659
5 4 4 4 4 1 5 0 660
4 4 4 4 4 1 0 5 661
6 2 4 2 2 1 0 3 5 0 0 2 55 34
4 2 4 4 1 8 0 2 663
5 4 2 4 1 0 8 2 664
6 4 4 2 4 1 4 0 0 2 1 4 665 662
6 4 4 4 6 4 5 0 0 1 3 0 662 666
4 4 4 10 9 0 4 0 667
5 4 4 10 9 4 0 0 668
4 4 10 4 9 4 0 0 669
7 10 9 10 4 4 670
7 10 11 6 8 4 270
4 4 10 8 13 15 0 0 505
7 10 13 10 8 15 671
5 4 8 10 15 5 0 0 538
4 4 10 8 15 5 0 0 672
7 10 15 10 8 5 673
6 4 4 5 5 3 3 2 3 6 5 0 584 501
5 4 4 10 6 5 11 0 674
6 4 4 2 4 1 2 2 3 2 5 2 466 470
6 4 4 4 6 2 3 3 5 5 7 0 470 676
5 4 4 10 5 8 12 0 677
6 4 10 4 4 6 5 5 8 0 0 6 675 678
6 4 10 4 8 6 11 5 13 0 0 0 675 679
4 4 10 12 17 18 0 0 680
7 10 17 10 12 18 681
6 4 4 3 3 2 2 0 0 3 3 4 521 521
6 4 4 6 6 4 4 1 0 5 6 0 522 682
5 4 4 12 8 1 11 0 683
6 2 2 3 3 1 0 0 1 2 2 1 79 171
5 2 2 6 1 1 4 1 685
5 2 4 6 2 5 3 1 524
6 2 6 2 4 1 2 1 5 1 1 2 686 687
4 2 6 6 3 6 2 2 688
5 6 2 6 3 2 6 2 689
6 2 3 1 2 1 1 0 0 0 1 1 135 127
6 2 3 3 3 2 0 0 3 1 1 1 691 431
5 2 3 6 2 3 2 1 692
6 2 3 1 2 0 1 0 0 1 1 2 246 127
6 2 3 3 3 0 1 3 0 1 2 2 431 694
5 2 3 6 1 3 3 2 695
6 2 6 3 3 2 1 3 3 1 2 1 693 696
5 2 6 6 3 6 3 1 697
4 2 6 6 3 6 1 3 698
5 6 2 6 3 1 6 3 699
6 6 6 2 2 3 3 2 1 2 3 3 690 700
5 6 6 4 6 3 5 3 701
4 6 4 6 6 3 3 5 702
6 2 3 1 2 0 0 0 0 1 2 3 246 247
4 2 3 3 0 0 3 3 704
5 3 2 3 0 3 0 3 705
6 3 3 2 2 0 0 3 3 3 3 0 706 706
5 3 3 4 0 6 6 0 707
4 2 3 3 0 3 1 3 431
5 3 2 3 0 1 3 3 709
6 3 3 2 2 0 3 1 0 3 0 0 710 406
5 3 3 4 3 1 3 0 711
6 3 4 3 3 0 3 6 1 0 0 3 708 712
4 3 4 6 3 7 0 3 713
5 4 3 6 3 0 7 3 714
6 2 3 2 4 0 1 1 2 2 3 1 219 424
4 2 3 6 1 3 5 1 716
5 3 2 6 1 5 3 1 717
4 2 3 6 1 3 3 2 695
5 3 2 6 1 3 3 2 719
6 3 6 2 2 1 1 5 3 1 2 2 718 720
5 3 6 4 2 8 3 2 721
4 3 4 6 2 8 2 3 722
5 4 3 6 2 2 8 3 723
6 4 6 3 3 3 2 0 2 3 3 5 715 724
5 4 6 6 5 2 6 5 725
6 4 6 6 6 6 5 3 2 3 5 0 703 726
5 4 6 12 11 5 8 0 727
6 4 12 4 6 8 11 1 5 0 0 0 684 728
5 4 12 10 19 6 0 0 729
4 4 10 12 19 6 0 0 730
7 10 19 10 12 6 731
7 11 5 7 15 75 339
7 11 7 7 7 21 375
7 11 9 7 7 13 393
7 11 11 7 7 5 421
5 4 7 11 13 12 0 0 456
4 4 11 7 13 12 0 0 732
7 11 13 11 7 12 733
4 2 2 5 1 1 3 1 586
5 2 2 5 1 3 1 1 734
6 2 3 2 3 0 0 4 3 0 2 2 164 401
5 2 3 5 0 7 2 2 736
6 2 5 2 3 1 0 3 7 1 2 1 735 737
5 2 5 5 1 10 3 1 738
4 2 5 5 1 10 1 3 739
5 5 2 5 1 1 10 3 740
6 2 3 2 3 0 0 2 6 2 1 1 173 88
5 2 3 5 0 8 3 1 742
6 2 5 2 3 1 0 2 8 1 1 2 435 743
4 2 5 5 1 10 2 2 744
5 5 2 5 1 2 10 2 745
6 5 5 2 2 1 1 1 2 3 2 9 741 746
5 5 5 4 2 3 5 9 747
4 5 4 5 2 3 9 5 748
5 4 5 5 2 9 3 5 749
6 2 3 2 3 0 1 4 3 0 1 1 164 148
4 2 3 5 1 7 1 1 751
5 3 2 5 1 1 7 1 752
4 2 3 5 0 8 3 1 742
5 3 2 5 0 3 8 1 754
6 3 5 2 2 1 0 1 3 1 1 7 753 755
5 3 5 4 1 4 2 7 756
4 3 4 5 1 4 7 2 757
5 4 3 5 1 7 4 2 758
6 3 4 2 3 0 2 2 1 2 2 3 222 381
4 3 4 5 2 3 4 3 760
5 4 3 5 2 4 3 3 761
6 4 5 3 3 1 2 7 4 2 3 2 759 762
6 4 5 5 6 2 3 9 11 5 5 0 750 763
5 4 5 11 5 20 10 0 764
6 2 3 2 3 0 0 1 3 2 2 2 219 401
4 2 3 5 0 4 4 2 766
5 3 2 5 0 4 4 2 767
4 2 3 5 1 3 2 2 432
5 3 2 5 1 2 3 2 769
6 3 5 2 2 0 1 4 2 2 2 3 768 770
5 3 5 4 1 6 4 3 771
4 3 4 5 1 6 3 4 772
5 4 3 5 1 3 6 4 773
6 4 5 3 3 3 1 2 3 2 4 3 564 774
5 4 5 6 4 5 6 3 775
6 1 3 2 2 0 0 3 3 1 1 0 273 273
4 1 3 4 0 6 2 0 777
5 3 1 4 0 2 6 0 778
6 3 4 1 2 0 1 2 1 0 1 5 779 212
5 3 4 3 1 3 1 5 780
4 3 3 4 1 3 5 1 781
5 3 3 4 1 5 3 1 782
6 3 3 2 2 1 1 1 1 1 1 2 379 379
5 3 3 4 2 2 2 2 784
6 3 4 3 3 1 2 5 2 1 2 1 783 785
4 3 4 6 3 7 3 1 786
5 4 3 6 3 3 7 1 787
6 4 6 3 3 3 3 3 3 1 1 4 788 788
6 4 6 5 6 4 6 5 6 3 2 0 776 789
5 4 6 11 10 11 5 0 790
6 4 11 5 6 5 10 20 11 0 0 0 765 791
4 4 11 11 15 31 0 0 792
7 11 15 11 11 31 793
6 2 2 2 3 0 0 1 1 1 2 2 9 171
4 2 2 5 0 2 3 2 794
5 2 2 5 0 3 2 2 795
6 2 5 2 2 1 0 3 3 1 2 1 735 796
5 2 5 4 1 6 3 1 797
4 2 4 5 1 6 1 3 798
5 4 2 5 1 1 6 3 799
4 3 3 4 2 1 3 2 380
5 3 3 4 2 3 1 2 801
6 3 4 2 3 0 2 2 3 3 2 1 250 802
4 3 4 5 2 5 5 1 803
5 4 3 5 2 5 5 1 804
6 4 5 2 3 1 2 1 5 3 1 4 800 805
6 4 5 5 6 3 4 6 5 4 6 0 806 775
5 4 5 11 7 11 10 0 807
6 3 4 5 6 3 2 4 8 2 2 0 562 722
4 3 4 11 5 12 4 0 809
5 4 3 11 5 4 12 0 810
6 4 11 3 3 5 5 4 4 0 0 7 811 811
6 4 11 5 6 7 10 11 8 0 0 0 808 812
4 4 11 11 17 19 0 0 813
7 11 17 11 11 19 814
6 2 2 1 1 0 0 0 0 1 1 2 7 7
6 2 2 2 3 0 1 0 0 2 2 1 815 79
4 2 2 5 1 0 4 1 816
5 2 2 5 1 4 0 1 817
6 2 2 2 3 0 0 0 1 2 2 2 815 171
4 2 2 5 0 1 4 2 819
5 2 2 5 0 4 1 2 820
6 2 5 2 2 1 0 4 4 1 2 0 818 821
5 2 5 4 1 8 3 0 822
4 2 4 5 1 8 0 3 823
5 4 2 5 1 0 8 3 824
4 3 4 5 2 7 1 3 621
5 4 3 5 2 1 7 3 826
6 4 5 2 3 1 2 0 1 3 3 6 825 827
6 4 5 3 3 4 2 0 1 1 3 3 411 827
6 4 5 5 6 3 6 1 1 6 4 0 828 829
5 4 5 11 9 2 10 0 830
6 4 5 3 3 2 2 1 1 3 3 5 827 827
5 4 5 6 4 2 6 5 832
6 6 6 2 2 3 3 2 2 2 2 3 690 690
5 6 6 4 6 4 4 3 834
4 6 4 6 6 4 3 4 835
6 4 6 5 6 4 6 2 3 5 4 0 833 836
5 4 6 11 10 5 9 0 837
6 4 11 5 6 9 10 2 5 0 0 0 831 838
4 4 11 11 19 7 0 0 839
7 11 19 11 11 7 840
5 4 5 7 4 6 5 5 647
6 3 4 3 3 1 1 5 5 1 1 2 783 783
4 3 4 6 2 10 2 2 842
5 4 3 6 2 2 10 2 843
6 4 4 2 4 1 2 1 2 3 6 2 469 629
5 4 4 6 3 3 9 2 845
6 4 6 3 4 2 3 2 3 2 2 7 844 846
5 4 6 7 5 5 4 7 847
6 4 7 5 6 4 5 6 5 5 7 0 841 848
5 4 7 11 9 11 12 0 849
6 4 4 2 3 2 1 0 1 2 5 3 415 583
5 4 4 5 3 1 7 3 851
6 4 5 4 4 3 3 1 1 3 3 4 852 852
5 4 5 8 6 2 6 4 853
6 3 4 2 2 0 1 2 3 3 1 2 250 514
5 3 4 4 1 5 4 2 855
4 3 4 4 1 5 2 4 856
5 4 3 4 1 2 5 4 857
6 4 4 3 3 1 1 1 2 5 4 4 583 858
5 4 4 6 2 3 9 4 859
6 2 4 2 4 1 1 3 6 0 1 1 55 447
4 2 4 6 2 9 1 1 861
5 4 2 6 2 1 9 1 862
6 4 6 2 2 2 2 1 1 1 1 7 863 863
6 4 6 4 4 2 4 3 2 4 2 5 860 864
5 4 6 8 6 5 6 5 865
6 4 8 5 6 6 6 2 5 4 5 0 854 866
5 4 8 11 12 7 9 0 867
6 4 11 7 8 9 12 11 7 0 0 0 850 868
4 4 11 15 21 18 0 0 869
7 11 21 11 15 18 870
7 12 5 4 6 9 50
7 12 7 4 6 3 67
7 12 9 8 6 12 459
7 12 11 8 6 4 461
6 4 4 3 3 2 2 1 2 5 4 0 364 215
5 4 4 6 4 3 9 0 871
5 4 4 4 4 0 1 5 662
6 4 4 2 4 1 4 1 0 3 5 0 469 873
5 4 4 6 5 1 8 0 874
6 4 6 4 4 4 5 3 1 0 0 4 872 875
6 4 6 4 8 4 9 3 4 0 0 0 872 876
5 4 6 12 13 7 0 0 877
4 4 12 6 13 7 0 0 878
7 12 13 12 6 7 879
7 12 15 8 10 5 539
5 4 10 12 17 18 0 0 680
4 4 12 10 17 18 0 0 880
7 12 17 12 10 18 881
4 4 12 10 19 6 0 0 729
7 12 19 12 10 6 882
5 2 3 6 1 3 5 1 716
6 2 6 3 3 1 1 3 3 1 1 4 883 883
4 2 6 6 2 6 2 4 884
5 6 2 6 2 2 6 4 885
6 2 2 2 4 0 0 1 3 2 3 1 52 462
5 2 2 6 0 4 5 1 887
6 2 6 2 2 1 0 1 4 1 1 4 686 888
6 2 6 2 4 1 1 1 5 1 2 3 686 889
4 2 6 6 2 6 3 3 890
5 6 2 6 2 3 6 3 891
6 6 6 2 2 2 2 2 3 4 3 4 886 892
5 6 6 4 4 5 7 4 893
4 6 4 6 4 5 4 7 894
5 4 6 6 4 4 5 7 895
6 4 6 3 3 3 2 3 2 1 3 5 788 724
5 4 6 6 5 5 4 5 897
6 4 6 6 6 4 5 4 5 7 5 0 896 898
5 4 6 12 9 9 12 0 899
6 2 2 2 4 0 0 1 2 2 4 1 52 355
4 2 2 6 0 3 6 1 901
5 2 2 6 0 6 3 1 902
6 2 6 2 2 1 0 3 6 1 1 2 474 903
5 2 6 4 1 9 2 2 904
6 2 4 6 6 1 2 9 9 2 1 0 905 861
4 2 4 12 3 18 3 0 906
5 4 2 12 3 3 18 0 907
6 4 12 2 2 3 3 3 3 0 0 15 908 908
6 4 12 4 4 6 6 6 6 0 0 9 909 909
6 4 12 6 8 9 12 9 12 0 0 0 900 910
4 4 12 14 21 21 0 0 911
7 12 21 12 14 21 912
6 2 2 2 2 0 1 0 0 2 1 1 815 16
6 2 2 3 4 0 1 1 0 2 3 1 171 913
5 2 2 7 1 1 5 1 914
6 2 7 2 2 1 1 1 1 1 1 4 915 915
5 2 7 4 2 2 2 4 916
4 2 4 7 2 2 4 2 917
5 4 2 7 2 4 2 2 918
6 4 7 2 2 2 2 4 4 2 2 0 919 919
5 4 7 4 4 8 4 0 920
4 4 4 7 4 8 0 4 921
6 2 2 2 2 0 0 0 1 2 1 2 815 9
5 2 2 4 0 1 3 2 923
6 2 4 2 2 1 0 1 1 1 2 2 18 924
5 2 4 4 1 2 3 2 925
4 2 4 4 1 2 2 3 926
5 4 2 4 1 2 2 3 927
6 4 4 2 2 1 1 2 2 3 3 1 928 928
5 4 4 4 2 4 6 1 929
4 4 4 4 2 4 1 6 930
6 4 4 3 4 2 2 0 1 3 4 4 521 931
6 4 4 7 7 4 4 0 1 8 7 0 922 932
5 4 4 14 8 1 15 0 933
6 2 3 2 2 0 0 1 1 2 2 2 219 219
5 2 3 4 0 2 4 2 935
6 2 4 3 3 1 0 2 2 1 2 3 528 936
4 2 4 6 1 4 3 3 937
5 4 2 6 1 3 4 3 938
6 2 4 2 4 1 1 1 2 1 3 1 18 925
4 2 4 6 2 3 4 1 940
5 4 2 6 2 4 3 1 941
6 4 6 2 2 1 2 3 4 3 1 2 939 942
5 4 6 4 3 7 4 2 943
4 4 4 6 3 7 2 4 944
5 4 4 6 3 2 7 4 945
5 4 4 6 4 0 6 4 682
6 4 6 4 4 3 4 2 0 4 4 3 946 947
5 4 6 8 7 2 8 3 948
4 4 4 2 1 2 3 2 928
6 4 4 2 2 1 1 2 3 3 2 1 928 950
5 4 4 4 2 5 5 1 951
4 4 4 4 2 5 1 5 952
6 4 4 4 4 2 2 1 2 5 4 3 953 450
5 4 4 8 4 3 9 3 954
4 2 2 4 0 1 3 2 923
5 2 2 4 0 3 1 2 956
4 2 2 4 1 0 3 1 913
5 2 2 4 1 3 0 1 958
6 2 4 2 2 0 1 3 3 2 1 0 957 959
5 2 4 4 1 6 3 0 960
4 2 4 4 1 6 0 3 961
5 4 2 4 1 0 6 3 962
6 4 4 2 2 1 1 0 0 3 3 5 963 963
5 4 4 4 2 0 6 5 964
6 4 4 4 4 2 2 1 0 4 5 4 931 965
5 4 4 8 4 1 9 4 966
6 4 8 4 4 4 4 3 1 3 4 5 955 967
5 4 8 8 8 4 7 5 968
6 4 8 6 8 7 8 2 4 3 5 0 949 969
5 4 8 14 15 6 8 0 970
6 4 14 4 8 8 15 1 6 0 0 0 934 971
5 4 14 12 23 7 0 0 972
4 4 12 14 23 7 0 0 973
7 12 23 12 14 7 974"

#print axioms rows4

def wanted (q d : Nat) : List (Nat × Nat) :=
  (List.range 13).flatMap fun a =>
    ((List.range (q*a)).filter fun p =>
      decide (4≤a ∧ q<p ∧ 2*p<q*a ∧ p%d≠0)).map fun p => (a,p)

theorem listed3 : wanted 3 3 = keys3.reverse := by decide +kernel
theorem listed4 : wanted 4 2 = keys4.reverse := by decide +kernel

theorem wanted_mem {a q p d : Nat} (ha : 4≤a) (hu : a≤12)
    (hl : q<p) (hb : 2*p<q*a) (ho : p%d≠0) : (a,p) ∈ wanted q d := by
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_map.mpr
  exact ⟨p,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
    decide_eq_true ⟨ha,hl,hb,ho⟩⟩,rfl⟩

theorem entry3 {a p : Nat} (ha : 4≤a) (hu : a≤12)
    (hl : 3<p) (hb : 2*p<3*a) (ho : p%3≠0) : Entry 3 a p := by
  have h := wanted_mem ha hu hl hb ho
  rw [listed3,List.mem_reverse] at h
  exact rows3.one h

theorem entry4 {a p : Nat} (ha : 4≤a) (hu : a≤12)
    (hl : 4<p) (hb : 2*p<4*a) (ho : p%2≠0) : Entry 4 a p := by
  have h := wanted_mem ha hu hl hb ho
  rw [listed4,List.mem_reverse] at h
  exact rows4.one h

#print axioms entry3
#print axioms entry4
end RectangularH3.Wide29.Low35
