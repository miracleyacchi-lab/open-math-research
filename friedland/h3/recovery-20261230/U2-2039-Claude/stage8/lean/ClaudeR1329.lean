import ClaudeR1328
import JoinedClaudeH
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
namespace RectangularH3.ClaudeU2
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

/-- Second batch of absorbed existing theorems (AutoN: env65 modules in the
main path order; AutoGen2: conclusions with fixed or composite format
arguments), kernel-transferred in JoinedClaudeH.  Source theorems:
stage8/tables/NX.items. -/

def bandAuto2 (a b c:ℕ) : Prop :=
  RectangularH3.ClaudeAuto.ND1 a b c ∨
  RectangularH3.ClaudeAuto.ND2 a b c ∨
  RectangularH3.ClaudeAuto.ND3 a b c ∨
  RectangularH3.ClaudeAuto.ND4 a b c ∨
  RectangularH3.ClaudeAuto.ND7 a b c ∨
  RectangularH3.ClaudeAuto.ND8 a b c ∨
  RectangularH3.ClaudeAuto.ND9 a b c ∨
  RectangularH3.ClaudeAuto.ND11 a b c ∨
  RectangularH3.ClaudeAuto.ND12 a b c ∨
  RectangularH3.ClaudeAuto.ND13 a b c ∨
  RectangularH3.ClaudeAuto.ND16 a b c ∨
  RectangularH3.ClaudeAuto.ND17 a b c ∨
  RectangularH3.ClaudeAuto.ND18 a b c ∨
  RectangularH3.ClaudeAuto.ND19 a b c ∨
  RectangularH3.ClaudeAuto.ND20 a b c ∨
  RectangularH3.ClaudeAuto.ND22 a b c ∨
  RectangularH3.ClaudeAuto.ND25 a b c ∨
  RectangularH3.ClaudeAuto.ND26 a b c ∨
  RectangularH3.ClaudeAuto.ND27 a b c ∨
  RectangularH3.ClaudeAuto.ND28 a b c ∨
  RectangularH3.ClaudeAuto.ND29 a b c ∨
  RectangularH3.ClaudeAuto.ND30 a b c ∨
  RectangularH3.ClaudeAuto.ND31 a b c ∨
  RectangularH3.ClaudeAuto.ND32 a b c ∨
  RectangularH3.ClaudeAuto.ND33 a b c ∨
  RectangularH3.ClaudeAuto.ND35 a b c ∨
  RectangularH3.ClaudeAuto.ND36 a b c ∨
  RectangularH3.ClaudeAuto.ND37 a b c ∨
  RectangularH3.ClaudeAuto.ND38 a b c ∨
  RectangularH3.ClaudeAuto.ND39 a b c ∨
  RectangularH3.ClaudeAuto.ND41 a b c ∨
  RectangularH3.ClaudeAuto.ND42 a b c ∨
  RectangularH3.ClaudeAuto.ND47 a b c ∨
  RectangularH3.ClaudeAuto.ND49 a b c ∨
  RectangularH3.ClaudeAuto.ND50 a b c ∨
  RectangularH3.ClaudeAuto.ND51 a b c ∨
  RectangularH3.ClaudeAuto.ND52 a b c ∨
  RectangularH3.ClaudeAuto.ND53 a b c ∨
  RectangularH3.ClaudeAuto.ND54 a b c ∨
  RectangularH3.ClaudeAuto.ND55 a b c ∨
  RectangularH3.ClaudeAuto.ND56 a b c ∨
  RectangularH3.ClaudeAuto.ND57 a b c ∨
  RectangularH3.ClaudeAuto.ND58 a b c ∨
  RectangularH3.ClaudeAuto.ND59 a b c ∨
  RectangularH3.ClaudeAuto.ND60 a b c ∨
  RectangularH3.ClaudeAuto.ND61 a b c ∨
  RectangularH3.ClaudeAuto.ND62 a b c ∨
  RectangularH3.ClaudeAuto.ND63 a b c ∨
  RectangularH3.ClaudeAuto.ND64 a b c ∨
  RectangularH3.ClaudeAuto.ND65 a b c ∨
  RectangularH3.ClaudeAuto.ND66 a b c ∨
  RectangularH3.ClaudeAuto.ND67 a b c ∨
  RectangularH3.ClaudeAuto.ND68 a b c ∨
  RectangularH3.ClaudeAuto.ND69 a b c ∨
  RectangularH3.ClaudeAuto.ND70 a b c ∨
  RectangularH3.ClaudeAuto.ND72 a b c ∨
  RectangularH3.ClaudeAuto.ND73 a b c ∨
  RectangularH3.ClaudeAuto.ND74 a b c ∨
  RectangularH3.ClaudeAuto.ND75 a b c ∨
  RectangularH3.ClaudeAuto.ND76 a b c ∨
  RectangularH3.ClaudeAuto.ND77 a b c ∨
  RectangularH3.ClaudeAuto.ND78 a b c ∨
  RectangularH3.ClaudeAuto.ND79 a b c ∨
  RectangularH3.ClaudeAuto.ND81 a b c ∨
  RectangularH3.ClaudeAuto.ND82 a b c ∨
  RectangularH3.ClaudeAuto.ND83 a b c ∨
  RectangularH3.ClaudeAuto.ND85 a b c ∨
  RectangularH3.ClaudeAuto.ND86 a b c ∨
  RectangularH3.ClaudeAuto.ND87 a b c ∨
  RectangularH3.ClaudeAuto.ND89 a b c ∨
  RectangularH3.ClaudeAuto.ND90 a b c ∨
  RectangularH3.ClaudeAuto.ND91 a b c ∨
  RectangularH3.ClaudeAuto.ND92 a b c ∨
  RectangularH3.ClaudeAuto.ND93 a b c ∨
  RectangularH3.ClaudeAuto.ND95 a b c ∨
  RectangularH3.ClaudeAuto.ND96 a b c ∨
  RectangularH3.ClaudeAuto.ND97 a b c ∨
  RectangularH3.ClaudeAuto.ND98 a b c ∨
  RectangularH3.ClaudeAuto.ND99 a b c ∨
  RectangularH3.ClaudeAuto.ND100 a b c ∨
  RectangularH3.ClaudeAuto.ND101 a b c ∨
  RectangularH3.ClaudeAuto.ND102 a b c ∨
  RectangularH3.ClaudeAuto.ND104 a b c ∨
  RectangularH3.ClaudeAuto.ND105 a b c ∨
  RectangularH3.ClaudeAuto.ND107 a b c ∨
  RectangularH3.ClaudeAuto.ND108 a b c ∨
  RectangularH3.ClaudeAuto.ND109 a b c ∨
  RectangularH3.ClaudeAuto.ND110 a b c ∨
  RectangularH3.ClaudeAuto.ND111 a b c ∨
  RectangularH3.ClaudeAuto.ND112 a b c ∨
  RectangularH3.ClaudeAuto.ND113 a b c ∨
  RectangularH3.ClaudeAuto.ND114 a b c ∨
  RectangularH3.ClaudeAuto.ND115 a b c ∨
  RectangularH3.ClaudeAuto.ND116 a b c ∨
  RectangularH3.ClaudeAuto.ND117 a b c ∨
  RectangularH3.ClaudeAuto.ND118 a b c ∨
  RectangularH3.ClaudeAuto.ND119 a b c ∨
  RectangularH3.ClaudeAuto.ND122 a b c ∨
  RectangularH3.ClaudeAuto.ND123 a b c ∨
  RectangularH3.ClaudeAuto.ND124 a b c ∨
  RectangularH3.ClaudeAuto.ND126 a b c ∨
  RectangularH3.ClaudeAuto.ND127 a b c ∨
  RectangularH3.ClaudeAuto.ND128 a b c ∨
  RectangularH3.ClaudeAuto.ND129 a b c ∨
  RectangularH3.ClaudeAuto.ND130 a b c ∨
  RectangularH3.ClaudeAuto.ND131 a b c ∨
  RectangularH3.ClaudeAuto.ND133 a b c ∨
  RectangularH3.ClaudeAuto.ND134 a b c ∨
  RectangularH3.ClaudeAuto.ND136 a b c ∨
  RectangularH3.ClaudeAuto.ND137 a b c ∨
  RectangularH3.ClaudeAuto.ND138 a b c ∨
  RectangularH3.ClaudeAuto.ND139 a b c ∨
  RectangularH3.ClaudeAuto.ND140 a b c ∨
  RectangularH3.ClaudeAuto.ND141 a b c ∨
  RectangularH3.ClaudeAuto.ND142 a b c ∨
  RectangularH3.ClaudeAuto.ND143 a b c ∨
  RectangularH3.ClaudeAuto.ND144 a b c ∨
  RectangularH3.ClaudeAuto.ND145 a b c ∨
  RectangularH3.ClaudeAuto.ND146 a b c ∨
  RectangularH3.ClaudeAuto.ND148 a b c ∨
  RectangularH3.ClaudeAuto.ND149 a b c ∨
  RectangularH3.ClaudeAuto.ND151 a b c ∨
  RectangularH3.ClaudeAuto.ND152 a b c ∨
  RectangularH3.ClaudeAuto.ND153 a b c ∨
  RectangularH3.ClaudeAuto.ND155 a b c ∨
  RectangularH3.ClaudeAuto.ND156 a b c ∨
  RectangularH3.ClaudeAuto.ND158 a b c ∨
  RectangularH3.ClaudeAuto.ND159 a b c ∨
  RectangularH3.ClaudeAuto.ND161 a b c ∨
  RectangularH3.ClaudeAuto.ND162 a b c ∨
  RectangularH3.ClaudeAuto.ND163 a b c ∨
  RectangularH3.ClaudeAuto.ND164 a b c ∨
  RectangularH3.ClaudeAuto.ND165 a b c ∨
  RectangularH3.ClaudeAuto.ND166 a b c ∨
  RectangularH3.ClaudeAuto.ND168 a b c ∨
  RectangularH3.ClaudeAuto.ND169 a b c ∨
  RectangularH3.ClaudeAuto.ND170 a b c ∨
  RectangularH3.ClaudeAuto.ND171 a b c ∨
  RectangularH3.ClaudeAuto.ND172 a b c ∨
  RectangularH3.ClaudeAuto.ND174 a b c ∨
  RectangularH3.ClaudeAuto.ND175 a b c ∨
  RectangularH3.ClaudeAuto.ND176 a b c ∨
  RectangularH3.ClaudeAuto.ND177 a b c ∨
  RectangularH3.ClaudeAuto.ND178 a b c ∨
  RectangularH3.ClaudeAuto.ND179 a b c ∨
  RectangularH3.ClaudeAuto.ND180 a b c ∨
  RectangularH3.ClaudeAuto.ND185 a b c ∨
  RectangularH3.ClaudeAuto.ND187 a b c ∨
  RectangularH3.ClaudeAuto.ND188 a b c ∨
  RectangularH3.ClaudeAuto.ND189 a b c ∨
  RectangularH3.ClaudeAuto.ND191 a b c ∨
  RectangularH3.ClaudeAuto.ND192 a b c ∨
  RectangularH3.ClaudeAuto.ND193 a b c ∨
  RectangularH3.ClaudeAuto.ND196 a b c ∨
  RectangularH3.ClaudeAuto.ND197 a b c ∨
  RectangularH3.ClaudeAuto.ND199 a b c ∨
  RectangularH3.ClaudeAuto.ND201 a b c ∨
  RectangularH3.ClaudeAuto.ND202 a b c ∨
  RectangularH3.ClaudeAuto.ND204 a b c ∨
  RectangularH3.ClaudeAuto.ND205 a b c ∨
  RectangularH3.ClaudeAuto.ND208 a b c ∨
  RectangularH3.ClaudeAuto.ND209 a b c ∨
  RectangularH3.ClaudeAuto.ND212 a b c ∨
  RectangularH3.ClaudeAuto.ND213 a b c ∨
  RectangularH3.ClaudeAuto.ND214 a b c ∨
  RectangularH3.ClaudeAuto.ND215 a b c ∨
  RectangularH3.ClaudeAuto.ND216 a b c ∨
  RectangularH3.ClaudeAuto.ND217 a b c ∨
  RectangularH3.ClaudeAuto.ND218 a b c ∨
  RectangularH3.ClaudeAuto.ND220 a b c ∨
  RectangularH3.ClaudeAuto.ND221 a b c ∨
  RectangularH3.ClaudeAuto.XD2 a b c ∨
  RectangularH3.ClaudeAuto.XD3 a b c ∨
  RectangularH3.ClaudeAuto.XD4 a b c ∨
  RectangularH3.ClaudeAuto.XD5 a b c ∨
  RectangularH3.ClaudeAuto.XD6 a b c ∨
  RectangularH3.ClaudeAuto.XD7 a b c ∨
  RectangularH3.ClaudeAuto.XD8 a b c ∨
  RectangularH3.ClaudeAuto.XD9 a b c ∨
  RectangularH3.ClaudeAuto.XD10 a b c ∨
  RectangularH3.ClaudeAuto.XD11 a b c ∨
  RectangularH3.ClaudeAuto.XD12 a b c ∨
  RectangularH3.ClaudeAuto.XD13 a b c ∨
  RectangularH3.ClaudeAuto.XD14 a b c ∨
  RectangularH3.ClaudeAuto.XD15 a b c ∨
  RectangularH3.ClaudeAuto.XD16 a b c ∨
  RectangularH3.ClaudeAuto.XD17 a b c ∨
  RectangularH3.ClaudeAuto.XD18 a b c ∨
  RectangularH3.ClaudeAuto.XD19 a b c ∨
  RectangularH3.ClaudeAuto.XD20 a b c ∨
  RectangularH3.ClaudeAuto.XD21 a b c ∨
  RectangularH3.ClaudeAuto.XD22 a b c ∨
  RectangularH3.ClaudeAuto.XD23 a b c ∨
  RectangularH3.ClaudeAuto.XD25 a b c ∨
  RectangularH3.ClaudeAuto.XD26 a b c ∨
  RectangularH3.ClaudeAuto.XD27 a b c ∨
  RectangularH3.ClaudeAuto.XD28 a b c ∨
  RectangularH3.ClaudeAuto.XD30 a b c ∨
  RectangularH3.ClaudeAuto.XD31 a b c ∨
  RectangularH3.ClaudeAuto.XD32 a b c ∨
  RectangularH3.ClaudeAuto.XD33 a b c ∨
  RectangularH3.ClaudeAuto.XD34 a b c ∨
  RectangularH3.ClaudeAuto.XD35 a b c ∨
  RectangularH3.ClaudeAuto.XD36 a b c ∨
  RectangularH3.ClaudeAuto.XD37 a b c ∨
  RectangularH3.ClaudeAuto.XD38 a b c ∨
  RectangularH3.ClaudeAuto.XD39 a b c ∨
  RectangularH3.ClaudeAuto.XD40 a b c ∨
  RectangularH3.ClaudeAuto.XD41 a b c ∨
  RectangularH3.ClaudeAuto.XD42 a b c ∨
  RectangularH3.ClaudeAuto.XD44 a b c ∨
  RectangularH3.ClaudeAuto.XD45 a b c ∨
  RectangularH3.ClaudeAuto.XD46 a b c ∨
  RectangularH3.ClaudeAuto.XD47 a b c ∨
  RectangularH3.ClaudeAuto.XD48 a b c ∨
  RectangularH3.ClaudeAuto.XD49 a b c ∨
  RectangularH3.ClaudeAuto.XD50 a b c ∨
  RectangularH3.ClaudeAuto.XD51 a b c ∨
  RectangularH3.ClaudeAuto.XD52 a b c ∨
  RectangularH3.ClaudeAuto.XD53 a b c ∨
  RectangularH3.ClaudeAuto.XD54 a b c ∨
  RectangularH3.ClaudeAuto.XD55 a b c ∨
  RectangularH3.ClaudeAuto.XD56 a b c ∨
  RectangularH3.ClaudeAuto.XD57 a b c ∨
  RectangularH3.ClaudeAuto.XD58 a b c ∨
  RectangularH3.ClaudeAuto.XD59 a b c ∨
  RectangularH3.ClaudeAuto.XD60 a b c ∨
  RectangularH3.ClaudeAuto.XD62 a b c ∨
  RectangularH3.ClaudeAuto.XD63 a b c ∨
  RectangularH3.ClaudeAuto.XD64 a b c ∨
  RectangularH3.ClaudeAuto.XD65 a b c ∨
  RectangularH3.ClaudeAuto.XD66 a b c ∨
  RectangularH3.ClaudeAuto.XD67 a b c ∨
  RectangularH3.ClaudeAuto.XD68 a b c ∨
  RectangularH3.ClaudeAuto.XD69 a b c ∨
  RectangularH3.ClaudeAuto.XD70 a b c ∨
  RectangularH3.ClaudeAuto.XD71 a b c ∨
  RectangularH3.ClaudeAuto.XD72 a b c ∨
  RectangularH3.ClaudeAuto.XD73 a b c ∨
  RectangularH3.ClaudeAuto.XD74 a b c ∨
  RectangularH3.ClaudeAuto.XD75 a b c ∨
  RectangularH3.ClaudeAuto.XD76 a b c ∨
  RectangularH3.ClaudeAuto.XD77 a b c ∨
  RectangularH3.ClaudeAuto.XD78 a b c ∨
  RectangularH3.ClaudeAuto.XD79 a b c ∨
  RectangularH3.ClaudeAuto.XD80 a b c ∨
  RectangularH3.ClaudeAuto.XD81 a b c ∨
  RectangularH3.ClaudeAuto.XD82 a b c ∨
  RectangularH3.ClaudeAuto.XD83 a b c ∨
  RectangularH3.ClaudeAuto.XD84 a b c ∨
  RectangularH3.ClaudeAuto.XD85 a b c ∨
  RectangularH3.ClaudeAuto.XD86 a b c ∨
  RectangularH3.ClaudeAuto.XD87 a b c ∨
  RectangularH3.ClaudeAuto.XD88 a b c ∨
  RectangularH3.ClaudeAuto.XD89 a b c ∨
  RectangularH3.ClaudeAuto.XD90 a b c ∨
  RectangularH3.ClaudeAuto.XD91 a b c ∨
  RectangularH3.ClaudeAuto.XD92 a b c ∨
  RectangularH3.ClaudeAuto.XD93 a b c ∨
  RectangularH3.ClaudeAuto.XD94 a b c ∨
  RectangularH3.ClaudeAuto.XD95 a b c ∨
  RectangularH3.ClaudeAuto.XD96 a b c ∨
  RectangularH3.ClaudeAuto.XD97 a b c ∨
  RectangularH3.ClaudeAuto.XD98 a b c ∨
  RectangularH3.ClaudeAuto.XD99 a b c ∨
  RectangularH3.ClaudeAuto.XD100 a b c ∨
  RectangularH3.ClaudeAuto.XD101 a b c ∨
  RectangularH3.ClaudeAuto.XD102 a b c ∨
  RectangularH3.ClaudeAuto.XD103 a b c ∨
  RectangularH3.ClaudeAuto.XD104 a b c ∨
  RectangularH3.ClaudeAuto.XD105 a b c ∨
  RectangularH3.ClaudeAuto.XD106 a b c ∨
  RectangularH3.ClaudeAuto.XD107 a b c ∨
  RectangularH3.ClaudeAuto.XD108 a b c ∨
  RectangularH3.ClaudeAuto.XD109 a b c ∨
  RectangularH3.ClaudeAuto.XD110 a b c ∨
  RectangularH3.ClaudeAuto.XD111 a b c ∨
  RectangularH3.ClaudeAuto.XD112 a b c ∨
  RectangularH3.ClaudeAuto.XD113 a b c ∨
  RectangularH3.ClaudeAuto.XD114 a b c ∨
  RectangularH3.ClaudeAuto.XD115 a b c ∨
  RectangularH3.ClaudeAuto.XD116 a b c ∨
  RectangularH3.ClaudeAuto.XD117 a b c ∨
  RectangularH3.ClaudeAuto.XD118 a b c ∨
  RectangularH3.ClaudeAuto.XD119 a b c ∨
  RectangularH3.ClaudeAuto.XD121 a b c ∨
  RectangularH3.ClaudeAuto.XD122 a b c ∨
  RectangularH3.ClaudeAuto.XD123 a b c ∨
  RectangularH3.ClaudeAuto.XD124 a b c ∨
  RectangularH3.ClaudeAuto.XD126 a b c ∨
  RectangularH3.ClaudeAuto.XD127 a b c ∨
  RectangularH3.ClaudeAuto.XD128 a b c ∨
  RectangularH3.ClaudeAuto.XD129 a b c ∨
  RectangularH3.ClaudeAuto.XD130 a b c ∨
  RectangularH3.ClaudeAuto.XD131 a b c ∨
  RectangularH3.ClaudeAuto.XD132 a b c ∨
  RectangularH3.ClaudeAuto.XD133 a b c ∨
  RectangularH3.ClaudeAuto.XD134 a b c ∨
  RectangularH3.ClaudeAuto.XD135 a b c ∨
  RectangularH3.ClaudeAuto.XD136 a b c ∨
  RectangularH3.ClaudeAuto.XD138 a b c ∨
  RectangularH3.ClaudeAuto.XD139 a b c ∨
  RectangularH3.ClaudeAuto.XD140 a b c ∨
  RectangularH3.ClaudeAuto.XD141 a b c ∨
  RectangularH3.ClaudeAuto.XD142 a b c ∨
  RectangularH3.ClaudeAuto.XD143 a b c ∨
  RectangularH3.ClaudeAuto.XD144 a b c ∨
  RectangularH3.ClaudeAuto.XD145 a b c ∨
  RectangularH3.ClaudeAuto.XD146 a b c ∨
  RectangularH3.ClaudeAuto.XD147 a b c ∨
  RectangularH3.ClaudeAuto.XD148 a b c ∨
  RectangularH3.ClaudeAuto.XD150 a b c ∨
  RectangularH3.ClaudeAuto.XD151 a b c ∨
  RectangularH3.ClaudeAuto.XD153 a b c ∨
  RectangularH3.ClaudeAuto.XD154 a b c ∨
  RectangularH3.ClaudeAuto.XD155 a b c ∨
  RectangularH3.ClaudeAuto.XD156 a b c ∨
  RectangularH3.ClaudeAuto.XD157 a b c ∨
  RectangularH3.ClaudeAuto.XD158 a b c ∨
  RectangularH3.ClaudeAuto.XD159 a b c ∨
  RectangularH3.ClaudeAuto.XD160 a b c ∨
  RectangularH3.ClaudeAuto.XD162 a b c ∨
  RectangularH3.ClaudeAuto.XD163 a b c ∨
  RectangularH3.ClaudeAuto.XD164 a b c ∨
  RectangularH3.ClaudeAuto.XD165 a b c ∨
  RectangularH3.ClaudeAuto.XD166 a b c ∨
  RectangularH3.ClaudeAuto.XD167 a b c ∨
  RectangularH3.ClaudeAuto.XD168 a b c ∨
  RectangularH3.ClaudeAuto.XD169 a b c ∨
  RectangularH3.ClaudeAuto.XD171 a b c ∨
  RectangularH3.ClaudeAuto.XD172 a b c ∨
  RectangularH3.ClaudeAuto.XD173 a b c ∨
  RectangularH3.ClaudeAuto.XD174 a b c ∨
  RectangularH3.ClaudeAuto.XD176 a b c ∨
  RectangularH3.ClaudeAuto.XD177 a b c ∨
  RectangularH3.ClaudeAuto.XD178 a b c ∨
  RectangularH3.ClaudeAuto.XD179 a b c ∨
  RectangularH3.ClaudeAuto.XD180 a b c ∨
  RectangularH3.ClaudeAuto.XD182 a b c ∨
  RectangularH3.ClaudeAuto.XD183 a b c ∨
  RectangularH3.ClaudeAuto.XD184 a b c ∨
  RectangularH3.ClaudeAuto.XD186 a b c ∨
  RectangularH3.ClaudeAuto.XD187 a b c ∨
  RectangularH3.ClaudeAuto.XD188 a b c ∨
  RectangularH3.ClaudeAuto.XD189 a b c ∨
  RectangularH3.ClaudeAuto.XD190 a b c ∨
  RectangularH3.ClaudeAuto.XD191 a b c ∨
  RectangularH3.ClaudeAuto.XD192 a b c ∨
  RectangularH3.ClaudeAuto.XD193 a b c ∨
  RectangularH3.ClaudeAuto.XD194 a b c ∨
  RectangularH3.ClaudeAuto.XD195 a b c ∨
  RectangularH3.ClaudeAuto.XD196 a b c ∨
  RectangularH3.ClaudeAuto.XD197 a b c ∨
  RectangularH3.ClaudeAuto.XD198 a b c ∨
  RectangularH3.ClaudeAuto.XD199 a b c ∨
  RectangularH3.ClaudeAuto.XD200 a b c ∨
  RectangularH3.ClaudeAuto.XD201 a b c ∨
  RectangularH3.ClaudeAuto.XD202 a b c ∨
  RectangularH3.ClaudeAuto.XD203 a b c ∨
  RectangularH3.ClaudeAuto.XD204 a b c ∨
  RectangularH3.ClaudeAuto.XD205 a b c ∨
  RectangularH3.ClaudeAuto.XD206 a b c ∨
  RectangularH3.ClaudeAuto.XD207 a b c ∨
  RectangularH3.ClaudeAuto.XD208 a b c ∨
  RectangularH3.ClaudeAuto.XD209 a b c ∨
  RectangularH3.ClaudeAuto.XD210 a b c ∨
  RectangularH3.ClaudeAuto.XD211 a b c ∨
  RectangularH3.ClaudeAuto.XD212 a b c ∨
  RectangularH3.ClaudeAuto.XD213 a b c ∨
  RectangularH3.ClaudeAuto.XD214 a b c ∨
  RectangularH3.ClaudeAuto.XD215 a b c ∨
  RectangularH3.ClaudeAuto.XD216 a b c ∨
  RectangularH3.ClaudeAuto.XD217 a b c ∨
  RectangularH3.ClaudeAuto.XD218 a b c ∨
  RectangularH3.ClaudeAuto.XD219 a b c ∨
  RectangularH3.ClaudeAuto.XD220 a b c ∨
  RectangularH3.ClaudeAuto.XD221 a b c ∨
  RectangularH3.ClaudeAuto.XD222 a b c ∨
  RectangularH3.ClaudeAuto.XD223 a b c ∨
  RectangularH3.ClaudeAuto.XD224 a b c ∨
  RectangularH3.ClaudeAuto.XD225 a b c ∨
  RectangularH3.ClaudeAuto.XD227 a b c ∨
  RectangularH3.ClaudeAuto.XD228 a b c ∨
  RectangularH3.ClaudeAuto.XD229 a b c ∨
  RectangularH3.ClaudeAuto.XD230 a b c ∨
  RectangularH3.ClaudeAuto.XD231 a b c ∨
  RectangularH3.ClaudeAuto.XD232 a b c ∨
  RectangularH3.ClaudeAuto.XD233 a b c ∨
  RectangularH3.ClaudeAuto.XD234 a b c ∨
  RectangularH3.ClaudeAuto.XD235 a b c ∨
  RectangularH3.ClaudeAuto.XD236 a b c ∨
  RectangularH3.ClaudeAuto.XD237 a b c ∨
  RectangularH3.ClaudeAuto.XD238 a b c ∨
  RectangularH3.ClaudeAuto.XD239 a b c ∨
  RectangularH3.ClaudeAuto.XD240 a b c ∨
  RectangularH3.ClaudeAuto.XD241 a b c ∨
  RectangularH3.ClaudeAuto.XD242 a b c ∨
  RectangularH3.ClaudeAuto.XD243 a b c ∨
  RectangularH3.ClaudeAuto.XD244 a b c ∨
  RectangularH3.ClaudeAuto.XD245 a b c ∨
  RectangularH3.ClaudeAuto.XD246 a b c ∨
  RectangularH3.ClaudeAuto.XD247 a b c ∨
  RectangularH3.ClaudeAuto.XD249 a b c ∨
  RectangularH3.ClaudeAuto.XD250 a b c ∨
  RectangularH3.ClaudeAuto.XD251 a b c ∨
  RectangularH3.ClaudeAuto.XD252 a b c ∨
  RectangularH3.ClaudeAuto.XD253 a b c ∨
  RectangularH3.ClaudeAuto.XD254 a b c ∨
  RectangularH3.ClaudeAuto.XD255 a b c ∨
  RectangularH3.ClaudeAuto.XD256 a b c ∨
  RectangularH3.ClaudeAuto.XD257 a b c ∨
  RectangularH3.ClaudeAuto.XD258 a b c ∨
  RectangularH3.ClaudeAuto.XD259 a b c ∨
  RectangularH3.ClaudeAuto.XD260 a b c ∨
  RectangularH3.ClaudeAuto.XD261 a b c ∨
  RectangularH3.ClaudeAuto.XD262 a b c ∨
  RectangularH3.ClaudeAuto.XD263 a b c ∨
  RectangularH3.ClaudeAuto.XD264 a b c ∨
  RectangularH3.ClaudeAuto.XD265 a b c ∨
  RectangularH3.ClaudeAuto.XD266 a b c ∨
  RectangularH3.ClaudeAuto.XD267 a b c ∨
  RectangularH3.ClaudeAuto.XD268 a b c ∨
  RectangularH3.ClaudeAuto.XD269 a b c ∨
  RectangularH3.ClaudeAuto.XD270 a b c ∨
  RectangularH3.ClaudeAuto.XD271 a b c ∨
  RectangularH3.ClaudeAuto.XD272 a b c ∨
  RectangularH3.ClaudeAuto.XD273 a b c ∨
  RectangularH3.ClaudeAuto.XD274 a b c ∨
  RectangularH3.ClaudeAuto.XD275 a b c ∨
  RectangularH3.ClaudeAuto.XD276 a b c ∨
  RectangularH3.ClaudeAuto.XD277 a b c ∨
  RectangularH3.ClaudeAuto.XD279 a b c ∨
  RectangularH3.ClaudeAuto.XD280 a b c ∨
  RectangularH3.ClaudeAuto.XD281 a b c ∨
  RectangularH3.ClaudeAuto.XD282 a b c ∨
  RectangularH3.ClaudeAuto.XD283 a b c ∨
  RectangularH3.ClaudeAuto.XD284 a b c ∨
  RectangularH3.ClaudeAuto.XD287 a b c ∨
  RectangularH3.ClaudeAuto.XD288 a b c ∨
  RectangularH3.ClaudeAuto.XD290 a b c ∨
  RectangularH3.ClaudeAuto.XD291 a b c ∨
  RectangularH3.ClaudeAuto.XD292 a b c ∨
  RectangularH3.ClaudeAuto.XD293 a b c ∨
  RectangularH3.ClaudeAuto.XD294 a b c ∨
  RectangularH3.ClaudeAuto.XD295 a b c ∨
  RectangularH3.ClaudeAuto.XD296 a b c ∨
  RectangularH3.ClaudeAuto.XD297 a b c ∨
  RectangularH3.ClaudeAuto.XD298 a b c ∨
  RectangularH3.ClaudeAuto.XD299 a b c ∨
  RectangularH3.ClaudeAuto.XD300 a b c ∨
  RectangularH3.ClaudeAuto.XD301 a b c ∨
  RectangularH3.ClaudeAuto.XD302 a b c ∨
  RectangularH3.ClaudeAuto.XD303 a b c ∨
  RectangularH3.ClaudeAuto.XD304 a b c ∨
  RectangularH3.ClaudeAuto.XD305 a b c ∨
  RectangularH3.ClaudeAuto.XD306 a b c ∨
  RectangularH3.ClaudeAuto.XD307 a b c ∨
  RectangularH3.ClaudeAuto.XD308 a b c ∨
  RectangularH3.ClaudeAuto.XD309 a b c ∨
  RectangularH3.ClaudeAuto.XD310 a b c ∨
  RectangularH3.ClaudeAuto.XD311 a b c ∨
  RectangularH3.ClaudeAuto.XD312 a b c ∨
  RectangularH3.ClaudeAuto.XD313 a b c ∨
  RectangularH3.ClaudeAuto.XD314 a b c ∨
  RectangularH3.ClaudeAuto.XD315 a b c ∨
  RectangularH3.ClaudeAuto.XD316 a b c ∨
  RectangularH3.ClaudeAuto.XD317 a b c ∨
  RectangularH3.ClaudeAuto.XD318 a b c ∨
  RectangularH3.ClaudeAuto.XD319 a b c ∨
  RectangularH3.ClaudeAuto.XD320 a b c ∨
  RectangularH3.ClaudeAuto.XD321 a b c ∨
  RectangularH3.ClaudeAuto.XD322 a b c ∨
  RectangularH3.ClaudeAuto.XD323 a b c ∨
  RectangularH3.ClaudeAuto.XD324 a b c ∨
  RectangularH3.ClaudeAuto.XD325 a b c ∨
  RectangularH3.ClaudeAuto.XD326 a b c ∨
  RectangularH3.ClaudeAuto.XD327 a b c ∨
  RectangularH3.ClaudeAuto.XD328 a b c ∨
  RectangularH3.ClaudeAuto.XD329 a b c ∨
  RectangularH3.ClaudeAuto.XD330 a b c ∨
  RectangularH3.ClaudeAuto.XD331 a b c ∨
  RectangularH3.ClaudeAuto.XD332 a b c ∨
  RectangularH3.ClaudeAuto.XD333 a b c ∨
  RectangularH3.ClaudeAuto.XD334 a b c ∨
  RectangularH3.ClaudeAuto.XD335 a b c ∨
  RectangularH3.ClaudeAuto.XD336 a b c ∨
  RectangularH3.ClaudeAuto.XD337 a b c ∨
  RectangularH3.ClaudeAuto.XD338 a b c ∨
  RectangularH3.ClaudeAuto.XD340 a b c ∨
  RectangularH3.ClaudeAuto.XD341 a b c ∨
  RectangularH3.ClaudeAuto.XD342 a b c ∨
  RectangularH3.ClaudeAuto.XD343 a b c ∨
  RectangularH3.ClaudeAuto.XD344 a b c ∨
  RectangularH3.ClaudeAuto.XD345 a b c ∨
  RectangularH3.ClaudeAuto.XD346 a b c ∨
  RectangularH3.ClaudeAuto.XD347 a b c ∨
  RectangularH3.ClaudeAuto.XD348 a b c ∨
  RectangularH3.ClaudeAuto.XD349 a b c ∨
  RectangularH3.ClaudeAuto.XD350 a b c ∨
  RectangularH3.ClaudeAuto.XD351 a b c ∨
  RectangularH3.ClaudeAuto.XD352 a b c ∨
  RectangularH3.ClaudeAuto.XD353 a b c ∨
  RectangularH3.ClaudeAuto.XD354 a b c ∨
  RectangularH3.ClaudeAuto.XD356 a b c ∨
  RectangularH3.ClaudeAuto.XD357 a b c ∨
  RectangularH3.ClaudeAuto.XD358 a b c ∨
  RectangularH3.ClaudeAuto.XD359 a b c ∨
  RectangularH3.ClaudeAuto.XD360 a b c ∨
  RectangularH3.ClaudeAuto.XD361 a b c ∨
  RectangularH3.ClaudeAuto.XD362 a b c ∨
  RectangularH3.ClaudeAuto.XD363 a b c ∨
  RectangularH3.ClaudeAuto.XD364 a b c ∨
  RectangularH3.ClaudeAuto.XD365 a b c ∨
  RectangularH3.ClaudeAuto.XD366 a b c ∨
  RectangularH3.ClaudeAuto.XD368 a b c ∨
  RectangularH3.ClaudeAuto.XD369 a b c ∨
  RectangularH3.ClaudeAuto.XD370 a b c ∨
  RectangularH3.ClaudeAuto.XD371 a b c ∨
  RectangularH3.ClaudeAuto.XD372 a b c ∨
  RectangularH3.ClaudeAuto.XD373 a b c ∨
  RectangularH3.ClaudeAuto.XD374 a b c ∨
  RectangularH3.ClaudeAuto.XD375 a b c ∨
  RectangularH3.ClaudeAuto.XD376 a b c ∨
  RectangularH3.ClaudeAuto.XD377 a b c ∨
  RectangularH3.ClaudeAuto.XD378 a b c ∨
  RectangularH3.ClaudeAuto.XD379 a b c ∨
  RectangularH3.ClaudeAuto.XD380 a b c ∨
  RectangularH3.ClaudeAuto.XD381 a b c ∨
  RectangularH3.ClaudeAuto.XD382 a b c ∨
  RectangularH3.ClaudeAuto.XD383 a b c ∨
  RectangularH3.ClaudeAuto.XD384 a b c ∨
  RectangularH3.ClaudeAuto.XD385 a b c ∨
  RectangularH3.ClaudeAuto.XD386 a b c ∨
  RectangularH3.ClaudeAuto.XD387 a b c ∨
  RectangularH3.ClaudeAuto.XD388 a b c ∨
  RectangularH3.ClaudeAuto.XD389 a b c ∨
  RectangularH3.ClaudeAuto.XD390 a b c ∨
  RectangularH3.ClaudeAuto.XD391 a b c ∨
  RectangularH3.ClaudeAuto.XD392 a b c ∨
  RectangularH3.ClaudeAuto.XD393 a b c ∨
  RectangularH3.ClaudeAuto.XD394 a b c ∨
  RectangularH3.ClaudeAuto.XD395 a b c ∨
  RectangularH3.ClaudeAuto.XD396 a b c ∨
  RectangularH3.ClaudeAuto.XD397 a b c ∨
  RectangularH3.ClaudeAuto.XD398 a b c ∨
  RectangularH3.ClaudeAuto.XD399 a b c ∨
  RectangularH3.ClaudeAuto.XD400 a b c ∨
  RectangularH3.ClaudeAuto.XD401 a b c ∨
  RectangularH3.ClaudeAuto.XD402 a b c ∨
  RectangularH3.ClaudeAuto.XD403 a b c ∨
  RectangularH3.ClaudeAuto.XD404 a b c ∨
  RectangularH3.ClaudeAuto.XD405 a b c ∨
  RectangularH3.ClaudeAuto.XD406 a b c ∨
  RectangularH3.ClaudeAuto.XD407 a b c ∨
  RectangularH3.ClaudeAuto.XD408 a b c ∨
  RectangularH3.ClaudeAuto.XD410 a b c ∨
  RectangularH3.ClaudeAuto.XD412 a b c ∨
  RectangularH3.ClaudeAuto.XD413 a b c ∨
  RectangularH3.ClaudeAuto.XD414 a b c ∨
  RectangularH3.ClaudeAuto.XD415 a b c ∨
  RectangularH3.ClaudeAuto.XD417 a b c ∨
  RectangularH3.ClaudeAuto.XD418 a b c ∨
  RectangularH3.ClaudeAuto.XD419 a b c ∨
  RectangularH3.ClaudeAuto.XD420 a b c ∨
  RectangularH3.ClaudeAuto.XD421 a b c ∨
  RectangularH3.ClaudeAuto.XD422 a b c ∨
  RectangularH3.ClaudeAuto.XD423 a b c ∨
  RectangularH3.ClaudeAuto.XD424 a b c ∨
  RectangularH3.ClaudeAuto.XD425 a b c ∨
  RectangularH3.ClaudeAuto.XD426 a b c ∨
  RectangularH3.ClaudeAuto.XD427 a b c ∨
  RectangularH3.ClaudeAuto.XD428 a b c ∨
  RectangularH3.ClaudeAuto.XD429 a b c ∨
  RectangularH3.ClaudeAuto.XD430 a b c ∨
  RectangularH3.ClaudeAuto.XD431 a b c ∨
  RectangularH3.ClaudeAuto.XD432 a b c ∨
  RectangularH3.ClaudeAuto.XD433 a b c ∨
  RectangularH3.ClaudeAuto.XD435 a b c ∨
  RectangularH3.ClaudeAuto.XD436 a b c ∨
  RectangularH3.ClaudeAuto.XD437 a b c ∨
  RectangularH3.ClaudeAuto.XD439 a b c ∨
  RectangularH3.ClaudeAuto.XD440 a b c ∨
  RectangularH3.ClaudeAuto.XD441 a b c ∨
  RectangularH3.ClaudeAuto.XD442 a b c ∨
  RectangularH3.ClaudeAuto.XD443 a b c ∨
  RectangularH3.ClaudeAuto.XD444 a b c ∨
  RectangularH3.ClaudeAuto.XD445 a b c ∨
  RectangularH3.ClaudeAuto.XD446 a b c ∨
  RectangularH3.ClaudeAuto.XD447 a b c ∨
  RectangularH3.ClaudeAuto.XD448 a b c ∨
  RectangularH3.ClaudeAuto.XD449 a b c ∨
  RectangularH3.ClaudeAuto.XD450 a b c ∨
  RectangularH3.ClaudeAuto.XD451 a b c ∨
  RectangularH3.ClaudeAuto.XD453 a b c ∨
  RectangularH3.ClaudeAuto.XD454 a b c ∨
  RectangularH3.ClaudeAuto.XD455 a b c ∨
  RectangularH3.ClaudeAuto.XD456 a b c ∨
  RectangularH3.ClaudeAuto.XD457 a b c ∨
  RectangularH3.ClaudeAuto.XD458 a b c ∨
  RectangularH3.ClaudeAuto.XD459 a b c ∨
  RectangularH3.ClaudeAuto.XD460 a b c ∨
  RectangularH3.ClaudeAuto.XD461 a b c ∨
  RectangularH3.ClaudeAuto.XD462 a b c ∨
  RectangularH3.ClaudeAuto.XD463 a b c ∨
  RectangularH3.ClaudeAuto.XD464 a b c ∨
  RectangularH3.ClaudeAuto.XD465 a b c ∨
  RectangularH3.ClaudeAuto.XD466 a b c ∨
  RectangularH3.ClaudeAuto.XD467 a b c ∨
  RectangularH3.ClaudeAuto.XD468 a b c ∨
  RectangularH3.ClaudeAuto.XD469 a b c ∨
  RectangularH3.ClaudeAuto.XD470 a b c ∨
  RectangularH3.ClaudeAuto.XD471 a b c ∨
  RectangularH3.ClaudeAuto.XD472 a b c ∨
  RectangularH3.ClaudeAuto.XD473 a b c ∨
  RectangularH3.ClaudeAuto.XD474 a b c ∨
  RectangularH3.ClaudeAuto.XD475 a b c ∨
  RectangularH3.ClaudeAuto.XD476 a b c ∨
  RectangularH3.ClaudeAuto.XD477 a b c ∨
  RectangularH3.ClaudeAuto.XD478 a b c ∨
  RectangularH3.ClaudeAuto.XD479 a b c ∨
  RectangularH3.ClaudeAuto.XD481 a b c ∨
  RectangularH3.ClaudeAuto.XD482 a b c ∨
  RectangularH3.ClaudeAuto.XD483 a b c ∨
  RectangularH3.ClaudeAuto.XD484 a b c ∨
  RectangularH3.ClaudeAuto.XD485 a b c ∨
  RectangularH3.ClaudeAuto.XD486 a b c ∨
  RectangularH3.ClaudeAuto.XD487 a b c ∨
  RectangularH3.ClaudeAuto.XD488 a b c ∨
  RectangularH3.ClaudeAuto.XD489 a b c

theorem gridAuto2 {a b c:ℕ} (st:Strict a b c) (h0:bandAuto2 a b c) :
    GridSpan a b c (expected a b c) :=
  (h0.elim (fun h => RectangularH3.ClaudeAuto.NG1 _ _ _ st h) fun h1 =>
    (h1.elim (fun h => RectangularH3.ClaudeAuto.NG2 _ _ _ st h) fun h2 =>
    (h2.elim (fun h => RectangularH3.ClaudeAuto.NG3 _ _ _ st h) fun h3 =>
    (h3.elim (fun h => RectangularH3.ClaudeAuto.NG4 _ _ _ st h) fun h4 =>
    (h4.elim (fun h => RectangularH3.ClaudeAuto.NG7 _ _ _ st h) fun h5 =>
    (h5.elim (fun h => RectangularH3.ClaudeAuto.NG8 _ _ _ st h) fun h6 =>
    (h6.elim (fun h => RectangularH3.ClaudeAuto.NG9 _ _ _ st h) fun h7 =>
    (h7.elim (fun h => RectangularH3.ClaudeAuto.NG11 _ _ _ st h) fun h8 =>
    (h8.elim (fun h => RectangularH3.ClaudeAuto.NG12 _ _ _ st h) fun h9 =>
    (h9.elim (fun h => RectangularH3.ClaudeAuto.NG13 _ _ _ st h) fun h10 =>
    (h10.elim (fun h => RectangularH3.ClaudeAuto.NG16 _ _ _ st h) fun h11 =>
    (h11.elim (fun h => RectangularH3.ClaudeAuto.NG17 _ _ _ st h) fun h12 =>
    (h12.elim (fun h => RectangularH3.ClaudeAuto.NG18 _ _ _ st h) fun h13 =>
    (h13.elim (fun h => RectangularH3.ClaudeAuto.NG19 _ _ _ st h) fun h14 =>
    (h14.elim (fun h => RectangularH3.ClaudeAuto.NG20 _ _ _ st h) fun h15 =>
    (h15.elim (fun h => RectangularH3.ClaudeAuto.NG22 _ _ _ st h) fun h16 =>
    (h16.elim (fun h => RectangularH3.ClaudeAuto.NG25 _ _ _ st h) fun h17 =>
    (h17.elim (fun h => RectangularH3.ClaudeAuto.NG26 _ _ _ st h) fun h18 =>
    (h18.elim (fun h => RectangularH3.ClaudeAuto.NG27 _ _ _ st h) fun h19 =>
    (h19.elim (fun h => RectangularH3.ClaudeAuto.NG28 _ _ _ st h) fun h20 =>
    (h20.elim (fun h => RectangularH3.ClaudeAuto.NG29 _ _ _ st h) fun h21 =>
    (h21.elim (fun h => RectangularH3.ClaudeAuto.NG30 _ _ _ st h) fun h22 =>
    (h22.elim (fun h => RectangularH3.ClaudeAuto.NG31 _ _ _ st h) fun h23 =>
    (h23.elim (fun h => RectangularH3.ClaudeAuto.NG32 _ _ _ st h) fun h24 =>
    (h24.elim (fun h => RectangularH3.ClaudeAuto.NG33 _ _ _ st h) fun h25 =>
    (h25.elim (fun h => RectangularH3.ClaudeAuto.NG35 _ _ _ st h) fun h26 =>
    (h26.elim (fun h => RectangularH3.ClaudeAuto.NG36 _ _ _ st h) fun h27 =>
    (h27.elim (fun h => RectangularH3.ClaudeAuto.NG37 _ _ _ st h) fun h28 =>
    (h28.elim (fun h => RectangularH3.ClaudeAuto.NG38 _ _ _ st h) fun h29 =>
    (h29.elim (fun h => RectangularH3.ClaudeAuto.NG39 _ _ _ st h) fun h30 =>
    (h30.elim (fun h => RectangularH3.ClaudeAuto.NG41 _ _ _ st h) fun h31 =>
    (h31.elim (fun h => RectangularH3.ClaudeAuto.NG42 _ _ _ st h) fun h32 =>
    (h32.elim (fun h => RectangularH3.ClaudeAuto.NG47 _ _ _ st h) fun h33 =>
    (h33.elim (fun h => RectangularH3.ClaudeAuto.NG49 _ _ _ st h) fun h34 =>
    (h34.elim (fun h => RectangularH3.ClaudeAuto.NG50 _ _ _ st h) fun h35 =>
    (h35.elim (fun h => RectangularH3.ClaudeAuto.NG51 _ _ _ st h) fun h36 =>
    (h36.elim (fun h => RectangularH3.ClaudeAuto.NG52 _ _ _ st h) fun h37 =>
    (h37.elim (fun h => RectangularH3.ClaudeAuto.NG53 _ _ _ st h) fun h38 =>
    (h38.elim (fun h => RectangularH3.ClaudeAuto.NG54 _ _ _ st h) fun h39 =>
    (h39.elim (fun h => RectangularH3.ClaudeAuto.NG55 _ _ _ st h) fun h40 =>
    (h40.elim (fun h => RectangularH3.ClaudeAuto.NG56 _ _ _ st h) fun h41 =>
    (h41.elim (fun h => RectangularH3.ClaudeAuto.NG57 _ _ _ st h) fun h42 =>
    (h42.elim (fun h => RectangularH3.ClaudeAuto.NG58 _ _ _ st h) fun h43 =>
    (h43.elim (fun h => RectangularH3.ClaudeAuto.NG59 _ _ _ st h) fun h44 =>
    (h44.elim (fun h => RectangularH3.ClaudeAuto.NG60 _ _ _ st h) fun h45 =>
    (h45.elim (fun h => RectangularH3.ClaudeAuto.NG61 _ _ _ st h) fun h46 =>
    (h46.elim (fun h => RectangularH3.ClaudeAuto.NG62 _ _ _ st h) fun h47 =>
    (h47.elim (fun h => RectangularH3.ClaudeAuto.NG63 _ _ _ st h) fun h48 =>
    (h48.elim (fun h => RectangularH3.ClaudeAuto.NG64 _ _ _ st h) fun h49 =>
    (h49.elim (fun h => RectangularH3.ClaudeAuto.NG65 _ _ _ st h) fun h50 =>
    (h50.elim (fun h => RectangularH3.ClaudeAuto.NG66 _ _ _ st h) fun h51 =>
    (h51.elim (fun h => RectangularH3.ClaudeAuto.NG67 _ _ _ st h) fun h52 =>
    (h52.elim (fun h => RectangularH3.ClaudeAuto.NG68 _ _ _ st h) fun h53 =>
    (h53.elim (fun h => RectangularH3.ClaudeAuto.NG69 _ _ _ st h) fun h54 =>
    (h54.elim (fun h => RectangularH3.ClaudeAuto.NG70 _ _ _ st h) fun h55 =>
    (h55.elim (fun h => RectangularH3.ClaudeAuto.NG72 _ _ _ st h) fun h56 =>
    (h56.elim (fun h => RectangularH3.ClaudeAuto.NG73 _ _ _ st h) fun h57 =>
    (h57.elim (fun h => RectangularH3.ClaudeAuto.NG74 _ _ _ st h) fun h58 =>
    (h58.elim (fun h => RectangularH3.ClaudeAuto.NG75 _ _ _ st h) fun h59 =>
    (h59.elim (fun h => RectangularH3.ClaudeAuto.NG76 _ _ _ st h) fun h60 =>
    (h60.elim (fun h => RectangularH3.ClaudeAuto.NG77 _ _ _ st h) fun h61 =>
    (h61.elim (fun h => RectangularH3.ClaudeAuto.NG78 _ _ _ st h) fun h62 =>
    (h62.elim (fun h => RectangularH3.ClaudeAuto.NG79 _ _ _ st h) fun h63 =>
    (h63.elim (fun h => RectangularH3.ClaudeAuto.NG81 _ _ _ st h) fun h64 =>
    (h64.elim (fun h => RectangularH3.ClaudeAuto.NG82 _ _ _ st h) fun h65 =>
    (h65.elim (fun h => RectangularH3.ClaudeAuto.NG83 _ _ _ st h) fun h66 =>
    (h66.elim (fun h => RectangularH3.ClaudeAuto.NG85 _ _ _ st h) fun h67 =>
    (h67.elim (fun h => RectangularH3.ClaudeAuto.NG86 _ _ _ st h) fun h68 =>
    (h68.elim (fun h => RectangularH3.ClaudeAuto.NG87 _ _ _ st h) fun h69 =>
    (h69.elim (fun h => RectangularH3.ClaudeAuto.NG89 _ _ _ st h) fun h70 =>
    (h70.elim (fun h => RectangularH3.ClaudeAuto.NG90 _ _ _ st h) fun h71 =>
    (h71.elim (fun h => RectangularH3.ClaudeAuto.NG91 _ _ _ st h) fun h72 =>
    (h72.elim (fun h => RectangularH3.ClaudeAuto.NG92 _ _ _ st h) fun h73 =>
    (h73.elim (fun h => RectangularH3.ClaudeAuto.NG93 _ _ _ st h) fun h74 =>
    (h74.elim (fun h => RectangularH3.ClaudeAuto.NG95 _ _ _ st h) fun h75 =>
    (h75.elim (fun h => RectangularH3.ClaudeAuto.NG96 _ _ _ st h) fun h76 =>
    (h76.elim (fun h => RectangularH3.ClaudeAuto.NG97 _ _ _ st h) fun h77 =>
    (h77.elim (fun h => RectangularH3.ClaudeAuto.NG98 _ _ _ st h) fun h78 =>
    (h78.elim (fun h => RectangularH3.ClaudeAuto.NG99 _ _ _ st h) fun h79 =>
    (h79.elim (fun h => RectangularH3.ClaudeAuto.NG100 _ _ _ st h) fun h80 =>
    (h80.elim (fun h => RectangularH3.ClaudeAuto.NG101 _ _ _ st h) fun h81 =>
    (h81.elim (fun h => RectangularH3.ClaudeAuto.NG102 _ _ _ st h) fun h82 =>
    (h82.elim (fun h => RectangularH3.ClaudeAuto.NG104 _ _ _ st h) fun h83 =>
    (h83.elim (fun h => RectangularH3.ClaudeAuto.NG105 _ _ _ st h) fun h84 =>
    (h84.elim (fun h => RectangularH3.ClaudeAuto.NG107 _ _ _ st h) fun h85 =>
    (h85.elim (fun h => RectangularH3.ClaudeAuto.NG108 _ _ _ st h) fun h86 =>
    (h86.elim (fun h => RectangularH3.ClaudeAuto.NG109 _ _ _ st h) fun h87 =>
    (h87.elim (fun h => RectangularH3.ClaudeAuto.NG110 _ _ _ st h) fun h88 =>
    (h88.elim (fun h => RectangularH3.ClaudeAuto.NG111 _ _ _ st h) fun h89 =>
    (h89.elim (fun h => RectangularH3.ClaudeAuto.NG112 _ _ _ st h) fun h90 =>
    (h90.elim (fun h => RectangularH3.ClaudeAuto.NG113 _ _ _ st h) fun h91 =>
    (h91.elim (fun h => RectangularH3.ClaudeAuto.NG114 _ _ _ st h) fun h92 =>
    (h92.elim (fun h => RectangularH3.ClaudeAuto.NG115 _ _ _ st h) fun h93 =>
    (h93.elim (fun h => RectangularH3.ClaudeAuto.NG116 _ _ _ st h) fun h94 =>
    (h94.elim (fun h => RectangularH3.ClaudeAuto.NG117 _ _ _ st h) fun h95 =>
    (h95.elim (fun h => RectangularH3.ClaudeAuto.NG118 _ _ _ st h) fun h96 =>
    (h96.elim (fun h => RectangularH3.ClaudeAuto.NG119 _ _ _ st h) fun h97 =>
    (h97.elim (fun h => RectangularH3.ClaudeAuto.NG122 _ _ _ st h) fun h98 =>
    (h98.elim (fun h => RectangularH3.ClaudeAuto.NG123 _ _ _ st h) fun h99 =>
    (h99.elim (fun h => RectangularH3.ClaudeAuto.NG124 _ _ _ st h) fun h100 =>
    (h100.elim (fun h => RectangularH3.ClaudeAuto.NG126 _ _ _ st h) fun h101 =>
    (h101.elim (fun h => RectangularH3.ClaudeAuto.NG127 _ _ _ st h) fun h102 =>
    (h102.elim (fun h => RectangularH3.ClaudeAuto.NG128 _ _ _ st h) fun h103 =>
    (h103.elim (fun h => RectangularH3.ClaudeAuto.NG129 _ _ _ st h) fun h104 =>
    (h104.elim (fun h => RectangularH3.ClaudeAuto.NG130 _ _ _ st h) fun h105 =>
    (h105.elim (fun h => RectangularH3.ClaudeAuto.NG131 _ _ _ st h) fun h106 =>
    (h106.elim (fun h => RectangularH3.ClaudeAuto.NG133 _ _ _ st h) fun h107 =>
    (h107.elim (fun h => RectangularH3.ClaudeAuto.NG134 _ _ _ st h) fun h108 =>
    (h108.elim (fun h => RectangularH3.ClaudeAuto.NG136 _ _ _ st h) fun h109 =>
    (h109.elim (fun h => RectangularH3.ClaudeAuto.NG137 _ _ _ st h) fun h110 =>
    (h110.elim (fun h => RectangularH3.ClaudeAuto.NG138 _ _ _ st h) fun h111 =>
    (h111.elim (fun h => RectangularH3.ClaudeAuto.NG139 _ _ _ st h) fun h112 =>
    (h112.elim (fun h => RectangularH3.ClaudeAuto.NG140 _ _ _ st h) fun h113 =>
    (h113.elim (fun h => RectangularH3.ClaudeAuto.NG141 _ _ _ st h) fun h114 =>
    (h114.elim (fun h => RectangularH3.ClaudeAuto.NG142 _ _ _ st h) fun h115 =>
    (h115.elim (fun h => RectangularH3.ClaudeAuto.NG143 _ _ _ st h) fun h116 =>
    (h116.elim (fun h => RectangularH3.ClaudeAuto.NG144 _ _ _ st h) fun h117 =>
    (h117.elim (fun h => RectangularH3.ClaudeAuto.NG145 _ _ _ st h) fun h118 =>
    (h118.elim (fun h => RectangularH3.ClaudeAuto.NG146 _ _ _ st h) fun h119 =>
    (h119.elim (fun h => RectangularH3.ClaudeAuto.NG148 _ _ _ st h) fun h120 =>
    (h120.elim (fun h => RectangularH3.ClaudeAuto.NG149 _ _ _ st h) fun h121 =>
    (h121.elim (fun h => RectangularH3.ClaudeAuto.NG151 _ _ _ st h) fun h122 =>
    (h122.elim (fun h => RectangularH3.ClaudeAuto.NG152 _ _ _ st h) fun h123 =>
    (h123.elim (fun h => RectangularH3.ClaudeAuto.NG153 _ _ _ st h) fun h124 =>
    (h124.elim (fun h => RectangularH3.ClaudeAuto.NG155 _ _ _ st h) fun h125 =>
    (h125.elim (fun h => RectangularH3.ClaudeAuto.NG156 _ _ _ st h) fun h126 =>
    (h126.elim (fun h => RectangularH3.ClaudeAuto.NG158 _ _ _ st h) fun h127 =>
    (h127.elim (fun h => RectangularH3.ClaudeAuto.NG159 _ _ _ st h) fun h128 =>
    (h128.elim (fun h => RectangularH3.ClaudeAuto.NG161 _ _ _ st h) fun h129 =>
    (h129.elim (fun h => RectangularH3.ClaudeAuto.NG162 _ _ _ st h) fun h130 =>
    (h130.elim (fun h => RectangularH3.ClaudeAuto.NG163 _ _ _ st h) fun h131 =>
    (h131.elim (fun h => RectangularH3.ClaudeAuto.NG164 _ _ _ st h) fun h132 =>
    (h132.elim (fun h => RectangularH3.ClaudeAuto.NG165 _ _ _ st h) fun h133 =>
    (h133.elim (fun h => RectangularH3.ClaudeAuto.NG166 _ _ _ st h) fun h134 =>
    (h134.elim (fun h => RectangularH3.ClaudeAuto.NG168 _ _ _ st h) fun h135 =>
    (h135.elim (fun h => RectangularH3.ClaudeAuto.NG169 _ _ _ st h) fun h136 =>
    (h136.elim (fun h => RectangularH3.ClaudeAuto.NG170 _ _ _ st h) fun h137 =>
    (h137.elim (fun h => RectangularH3.ClaudeAuto.NG171 _ _ _ st h) fun h138 =>
    (h138.elim (fun h => RectangularH3.ClaudeAuto.NG172 _ _ _ st h) fun h139 =>
    (h139.elim (fun h => RectangularH3.ClaudeAuto.NG174 _ _ _ st h) fun h140 =>
    (h140.elim (fun h => RectangularH3.ClaudeAuto.NG175 _ _ _ st h) fun h141 =>
    (h141.elim (fun h => RectangularH3.ClaudeAuto.NG176 _ _ _ st h) fun h142 =>
    (h142.elim (fun h => RectangularH3.ClaudeAuto.NG177 _ _ _ st h) fun h143 =>
    (h143.elim (fun h => RectangularH3.ClaudeAuto.NG178 _ _ _ st h) fun h144 =>
    (h144.elim (fun h => RectangularH3.ClaudeAuto.NG179 _ _ _ st h) fun h145 =>
    (h145.elim (fun h => RectangularH3.ClaudeAuto.NG180 _ _ _ st h) fun h146 =>
    (h146.elim (fun h => RectangularH3.ClaudeAuto.NG185 _ _ _ st h) fun h147 =>
    (h147.elim (fun h => RectangularH3.ClaudeAuto.NG187 _ _ _ st h) fun h148 =>
    (h148.elim (fun h => RectangularH3.ClaudeAuto.NG188 _ _ _ st h) fun h149 =>
    (h149.elim (fun h => RectangularH3.ClaudeAuto.NG189 _ _ _ st h) fun h150 =>
    (h150.elim (fun h => RectangularH3.ClaudeAuto.NG191 _ _ _ st h) fun h151 =>
    (h151.elim (fun h => RectangularH3.ClaudeAuto.NG192 _ _ _ st h) fun h152 =>
    (h152.elim (fun h => RectangularH3.ClaudeAuto.NG193 _ _ _ st h) fun h153 =>
    (h153.elim (fun h => RectangularH3.ClaudeAuto.NG196 _ _ _ st h) fun h154 =>
    (h154.elim (fun h => RectangularH3.ClaudeAuto.NG197 _ _ _ st h) fun h155 =>
    (h155.elim (fun h => RectangularH3.ClaudeAuto.NG199 _ _ _ st h) fun h156 =>
    (h156.elim (fun h => RectangularH3.ClaudeAuto.NG201 _ _ _ st h) fun h157 =>
    (h157.elim (fun h => RectangularH3.ClaudeAuto.NG202 _ _ _ st h) fun h158 =>
    (h158.elim (fun h => RectangularH3.ClaudeAuto.NG204 _ _ _ st h) fun h159 =>
    (h159.elim (fun h => RectangularH3.ClaudeAuto.NG205 _ _ _ st h) fun h160 =>
    (h160.elim (fun h => RectangularH3.ClaudeAuto.NG208 _ _ _ st h) fun h161 =>
    (h161.elim (fun h => RectangularH3.ClaudeAuto.NG209 _ _ _ st h) fun h162 =>
    (h162.elim (fun h => RectangularH3.ClaudeAuto.NG212 _ _ _ st h) fun h163 =>
    (h163.elim (fun h => RectangularH3.ClaudeAuto.NG213 _ _ _ st h) fun h164 =>
    (h164.elim (fun h => RectangularH3.ClaudeAuto.NG214 _ _ _ st h) fun h165 =>
    (h165.elim (fun h => RectangularH3.ClaudeAuto.NG215 _ _ _ st h) fun h166 =>
    (h166.elim (fun h => RectangularH3.ClaudeAuto.NG216 _ _ _ st h) fun h167 =>
    (h167.elim (fun h => RectangularH3.ClaudeAuto.NG217 _ _ _ st h) fun h168 =>
    (h168.elim (fun h => RectangularH3.ClaudeAuto.NG218 _ _ _ st h) fun h169 =>
    (h169.elim (fun h => RectangularH3.ClaudeAuto.NG220 _ _ _ st h) fun h170 =>
    (h170.elim (fun h => RectangularH3.ClaudeAuto.NG221 _ _ _ st h) fun h171 =>
    (h171.elim (fun h => RectangularH3.ClaudeAuto.XG2 _ _ _ st h) fun h172 =>
    (h172.elim (fun h => RectangularH3.ClaudeAuto.XG3 _ _ _ st h) fun h173 =>
    (h173.elim (fun h => RectangularH3.ClaudeAuto.XG4 _ _ _ st h) fun h174 =>
    (h174.elim (fun h => RectangularH3.ClaudeAuto.XG5 _ _ _ st h) fun h175 =>
    (h175.elim (fun h => RectangularH3.ClaudeAuto.XG6 _ _ _ st h) fun h176 =>
    (h176.elim (fun h => RectangularH3.ClaudeAuto.XG7 _ _ _ st h) fun h177 =>
    (h177.elim (fun h => RectangularH3.ClaudeAuto.XG8 _ _ _ st h) fun h178 =>
    (h178.elim (fun h => RectangularH3.ClaudeAuto.XG9 _ _ _ st h) fun h179 =>
    (h179.elim (fun h => RectangularH3.ClaudeAuto.XG10 _ _ _ st h) fun h180 =>
    (h180.elim (fun h => RectangularH3.ClaudeAuto.XG11 _ _ _ st h) fun h181 =>
    (h181.elim (fun h => RectangularH3.ClaudeAuto.XG12 _ _ _ st h) fun h182 =>
    (h182.elim (fun h => RectangularH3.ClaudeAuto.XG13 _ _ _ st h) fun h183 =>
    (h183.elim (fun h => RectangularH3.ClaudeAuto.XG14 _ _ _ st h) fun h184 =>
    (h184.elim (fun h => RectangularH3.ClaudeAuto.XG15 _ _ _ st h) fun h185 =>
    (h185.elim (fun h => RectangularH3.ClaudeAuto.XG16 _ _ _ st h) fun h186 =>
    (h186.elim (fun h => RectangularH3.ClaudeAuto.XG17 _ _ _ st h) fun h187 =>
    (h187.elim (fun h => RectangularH3.ClaudeAuto.XG18 _ _ _ st h) fun h188 =>
    (h188.elim (fun h => RectangularH3.ClaudeAuto.XG19 _ _ _ st h) fun h189 =>
    (h189.elim (fun h => RectangularH3.ClaudeAuto.XG20 _ _ _ st h) fun h190 =>
    (h190.elim (fun h => RectangularH3.ClaudeAuto.XG21 _ _ _ st h) fun h191 =>
    (h191.elim (fun h => RectangularH3.ClaudeAuto.XG22 _ _ _ st h) fun h192 =>
    (h192.elim (fun h => RectangularH3.ClaudeAuto.XG23 _ _ _ st h) fun h193 =>
    (h193.elim (fun h => RectangularH3.ClaudeAuto.XG25 _ _ _ st h) fun h194 =>
    (h194.elim (fun h => RectangularH3.ClaudeAuto.XG26 _ _ _ st h) fun h195 =>
    (h195.elim (fun h => RectangularH3.ClaudeAuto.XG27 _ _ _ st h) fun h196 =>
    (h196.elim (fun h => RectangularH3.ClaudeAuto.XG28 _ _ _ st h) fun h197 =>
    (h197.elim (fun h => RectangularH3.ClaudeAuto.XG30 _ _ _ st h) fun h198 =>
    (h198.elim (fun h => RectangularH3.ClaudeAuto.XG31 _ _ _ st h) fun h199 =>
    (h199.elim (fun h => RectangularH3.ClaudeAuto.XG32 _ _ _ st h) fun h200 =>
    (h200.elim (fun h => RectangularH3.ClaudeAuto.XG33 _ _ _ st h) fun h201 =>
    (h201.elim (fun h => RectangularH3.ClaudeAuto.XG34 _ _ _ st h) fun h202 =>
    (h202.elim (fun h => RectangularH3.ClaudeAuto.XG35 _ _ _ st h) fun h203 =>
    (h203.elim (fun h => RectangularH3.ClaudeAuto.XG36 _ _ _ st h) fun h204 =>
    (h204.elim (fun h => RectangularH3.ClaudeAuto.XG37 _ _ _ st h) fun h205 =>
    (h205.elim (fun h => RectangularH3.ClaudeAuto.XG38 _ _ _ st h) fun h206 =>
    (h206.elim (fun h => RectangularH3.ClaudeAuto.XG39 _ _ _ st h) fun h207 =>
    (h207.elim (fun h => RectangularH3.ClaudeAuto.XG40 _ _ _ st h) fun h208 =>
    (h208.elim (fun h => RectangularH3.ClaudeAuto.XG41 _ _ _ st h) fun h209 =>
    (h209.elim (fun h => RectangularH3.ClaudeAuto.XG42 _ _ _ st h) fun h210 =>
    (h210.elim (fun h => RectangularH3.ClaudeAuto.XG44 _ _ _ st h) fun h211 =>
    (h211.elim (fun h => RectangularH3.ClaudeAuto.XG45 _ _ _ st h) fun h212 =>
    (h212.elim (fun h => RectangularH3.ClaudeAuto.XG46 _ _ _ st h) fun h213 =>
    (h213.elim (fun h => RectangularH3.ClaudeAuto.XG47 _ _ _ st h) fun h214 =>
    (h214.elim (fun h => RectangularH3.ClaudeAuto.XG48 _ _ _ st h) fun h215 =>
    (h215.elim (fun h => RectangularH3.ClaudeAuto.XG49 _ _ _ st h) fun h216 =>
    (h216.elim (fun h => RectangularH3.ClaudeAuto.XG50 _ _ _ st h) fun h217 =>
    (h217.elim (fun h => RectangularH3.ClaudeAuto.XG51 _ _ _ st h) fun h218 =>
    (h218.elim (fun h => RectangularH3.ClaudeAuto.XG52 _ _ _ st h) fun h219 =>
    (h219.elim (fun h => RectangularH3.ClaudeAuto.XG53 _ _ _ st h) fun h220 =>
    (h220.elim (fun h => RectangularH3.ClaudeAuto.XG54 _ _ _ st h) fun h221 =>
    (h221.elim (fun h => RectangularH3.ClaudeAuto.XG55 _ _ _ st h) fun h222 =>
    (h222.elim (fun h => RectangularH3.ClaudeAuto.XG56 _ _ _ st h) fun h223 =>
    (h223.elim (fun h => RectangularH3.ClaudeAuto.XG57 _ _ _ st h) fun h224 =>
    (h224.elim (fun h => RectangularH3.ClaudeAuto.XG58 _ _ _ st h) fun h225 =>
    (h225.elim (fun h => RectangularH3.ClaudeAuto.XG59 _ _ _ st h) fun h226 =>
    (h226.elim (fun h => RectangularH3.ClaudeAuto.XG60 _ _ _ st h) fun h227 =>
    (h227.elim (fun h => RectangularH3.ClaudeAuto.XG62 _ _ _ st h) fun h228 =>
    (h228.elim (fun h => RectangularH3.ClaudeAuto.XG63 _ _ _ st h) fun h229 =>
    (h229.elim (fun h => RectangularH3.ClaudeAuto.XG64 _ _ _ st h) fun h230 =>
    (h230.elim (fun h => RectangularH3.ClaudeAuto.XG65 _ _ _ st h) fun h231 =>
    (h231.elim (fun h => RectangularH3.ClaudeAuto.XG66 _ _ _ st h) fun h232 =>
    (h232.elim (fun h => RectangularH3.ClaudeAuto.XG67 _ _ _ st h) fun h233 =>
    (h233.elim (fun h => RectangularH3.ClaudeAuto.XG68 _ _ _ st h) fun h234 =>
    (h234.elim (fun h => RectangularH3.ClaudeAuto.XG69 _ _ _ st h) fun h235 =>
    (h235.elim (fun h => RectangularH3.ClaudeAuto.XG70 _ _ _ st h) fun h236 =>
    (h236.elim (fun h => RectangularH3.ClaudeAuto.XG71 _ _ _ st h) fun h237 =>
    (h237.elim (fun h => RectangularH3.ClaudeAuto.XG72 _ _ _ st h) fun h238 =>
    (h238.elim (fun h => RectangularH3.ClaudeAuto.XG73 _ _ _ st h) fun h239 =>
    (h239.elim (fun h => RectangularH3.ClaudeAuto.XG74 _ _ _ st h) fun h240 =>
    (h240.elim (fun h => RectangularH3.ClaudeAuto.XG75 _ _ _ st h) fun h241 =>
    (h241.elim (fun h => RectangularH3.ClaudeAuto.XG76 _ _ _ st h) fun h242 =>
    (h242.elim (fun h => RectangularH3.ClaudeAuto.XG77 _ _ _ st h) fun h243 =>
    (h243.elim (fun h => RectangularH3.ClaudeAuto.XG78 _ _ _ st h) fun h244 =>
    (h244.elim (fun h => RectangularH3.ClaudeAuto.XG79 _ _ _ st h) fun h245 =>
    (h245.elim (fun h => RectangularH3.ClaudeAuto.XG80 _ _ _ st h) fun h246 =>
    (h246.elim (fun h => RectangularH3.ClaudeAuto.XG81 _ _ _ st h) fun h247 =>
    (h247.elim (fun h => RectangularH3.ClaudeAuto.XG82 _ _ _ st h) fun h248 =>
    (h248.elim (fun h => RectangularH3.ClaudeAuto.XG83 _ _ _ st h) fun h249 =>
    (h249.elim (fun h => RectangularH3.ClaudeAuto.XG84 _ _ _ st h) fun h250 =>
    (h250.elim (fun h => RectangularH3.ClaudeAuto.XG85 _ _ _ st h) fun h251 =>
    (h251.elim (fun h => RectangularH3.ClaudeAuto.XG86 _ _ _ st h) fun h252 =>
    (h252.elim (fun h => RectangularH3.ClaudeAuto.XG87 _ _ _ st h) fun h253 =>
    (h253.elim (fun h => RectangularH3.ClaudeAuto.XG88 _ _ _ st h) fun h254 =>
    (h254.elim (fun h => RectangularH3.ClaudeAuto.XG89 _ _ _ st h) fun h255 =>
    (h255.elim (fun h => RectangularH3.ClaudeAuto.XG90 _ _ _ st h) fun h256 =>
    (h256.elim (fun h => RectangularH3.ClaudeAuto.XG91 _ _ _ st h) fun h257 =>
    (h257.elim (fun h => RectangularH3.ClaudeAuto.XG92 _ _ _ st h) fun h258 =>
    (h258.elim (fun h => RectangularH3.ClaudeAuto.XG93 _ _ _ st h) fun h259 =>
    (h259.elim (fun h => RectangularH3.ClaudeAuto.XG94 _ _ _ st h) fun h260 =>
    (h260.elim (fun h => RectangularH3.ClaudeAuto.XG95 _ _ _ st h) fun h261 =>
    (h261.elim (fun h => RectangularH3.ClaudeAuto.XG96 _ _ _ st h) fun h262 =>
    (h262.elim (fun h => RectangularH3.ClaudeAuto.XG97 _ _ _ st h) fun h263 =>
    (h263.elim (fun h => RectangularH3.ClaudeAuto.XG98 _ _ _ st h) fun h264 =>
    (h264.elim (fun h => RectangularH3.ClaudeAuto.XG99 _ _ _ st h) fun h265 =>
    (h265.elim (fun h => RectangularH3.ClaudeAuto.XG100 _ _ _ st h) fun h266 =>
    (h266.elim (fun h => RectangularH3.ClaudeAuto.XG101 _ _ _ st h) fun h267 =>
    (h267.elim (fun h => RectangularH3.ClaudeAuto.XG102 _ _ _ st h) fun h268 =>
    (h268.elim (fun h => RectangularH3.ClaudeAuto.XG103 _ _ _ st h) fun h269 =>
    (h269.elim (fun h => RectangularH3.ClaudeAuto.XG104 _ _ _ st h) fun h270 =>
    (h270.elim (fun h => RectangularH3.ClaudeAuto.XG105 _ _ _ st h) fun h271 =>
    (h271.elim (fun h => RectangularH3.ClaudeAuto.XG106 _ _ _ st h) fun h272 =>
    (h272.elim (fun h => RectangularH3.ClaudeAuto.XG107 _ _ _ st h) fun h273 =>
    (h273.elim (fun h => RectangularH3.ClaudeAuto.XG108 _ _ _ st h) fun h274 =>
    (h274.elim (fun h => RectangularH3.ClaudeAuto.XG109 _ _ _ st h) fun h275 =>
    (h275.elim (fun h => RectangularH3.ClaudeAuto.XG110 _ _ _ st h) fun h276 =>
    (h276.elim (fun h => RectangularH3.ClaudeAuto.XG111 _ _ _ st h) fun h277 =>
    (h277.elim (fun h => RectangularH3.ClaudeAuto.XG112 _ _ _ st h) fun h278 =>
    (h278.elim (fun h => RectangularH3.ClaudeAuto.XG113 _ _ _ st h) fun h279 =>
    (h279.elim (fun h => RectangularH3.ClaudeAuto.XG114 _ _ _ st h) fun h280 =>
    (h280.elim (fun h => RectangularH3.ClaudeAuto.XG115 _ _ _ st h) fun h281 =>
    (h281.elim (fun h => RectangularH3.ClaudeAuto.XG116 _ _ _ st h) fun h282 =>
    (h282.elim (fun h => RectangularH3.ClaudeAuto.XG117 _ _ _ st h) fun h283 =>
    (h283.elim (fun h => RectangularH3.ClaudeAuto.XG118 _ _ _ st h) fun h284 =>
    (h284.elim (fun h => RectangularH3.ClaudeAuto.XG119 _ _ _ st h) fun h285 =>
    (h285.elim (fun h => RectangularH3.ClaudeAuto.XG121 _ _ _ st h) fun h286 =>
    (h286.elim (fun h => RectangularH3.ClaudeAuto.XG122 _ _ _ st h) fun h287 =>
    (h287.elim (fun h => RectangularH3.ClaudeAuto.XG123 _ _ _ st h) fun h288 =>
    (h288.elim (fun h => RectangularH3.ClaudeAuto.XG124 _ _ _ st h) fun h289 =>
    (h289.elim (fun h => RectangularH3.ClaudeAuto.XG126 _ _ _ st h) fun h290 =>
    (h290.elim (fun h => RectangularH3.ClaudeAuto.XG127 _ _ _ st h) fun h291 =>
    (h291.elim (fun h => RectangularH3.ClaudeAuto.XG128 _ _ _ st h) fun h292 =>
    (h292.elim (fun h => RectangularH3.ClaudeAuto.XG129 _ _ _ st h) fun h293 =>
    (h293.elim (fun h => RectangularH3.ClaudeAuto.XG130 _ _ _ st h) fun h294 =>
    (h294.elim (fun h => RectangularH3.ClaudeAuto.XG131 _ _ _ st h) fun h295 =>
    (h295.elim (fun h => RectangularH3.ClaudeAuto.XG132 _ _ _ st h) fun h296 =>
    (h296.elim (fun h => RectangularH3.ClaudeAuto.XG133 _ _ _ st h) fun h297 =>
    (h297.elim (fun h => RectangularH3.ClaudeAuto.XG134 _ _ _ st h) fun h298 =>
    (h298.elim (fun h => RectangularH3.ClaudeAuto.XG135 _ _ _ st h) fun h299 =>
    (h299.elim (fun h => RectangularH3.ClaudeAuto.XG136 _ _ _ st h) fun h300 =>
    (h300.elim (fun h => RectangularH3.ClaudeAuto.XG138 _ _ _ st h) fun h301 =>
    (h301.elim (fun h => RectangularH3.ClaudeAuto.XG139 _ _ _ st h) fun h302 =>
    (h302.elim (fun h => RectangularH3.ClaudeAuto.XG140 _ _ _ st h) fun h303 =>
    (h303.elim (fun h => RectangularH3.ClaudeAuto.XG141 _ _ _ st h) fun h304 =>
    (h304.elim (fun h => RectangularH3.ClaudeAuto.XG142 _ _ _ st h) fun h305 =>
    (h305.elim (fun h => RectangularH3.ClaudeAuto.XG143 _ _ _ st h) fun h306 =>
    (h306.elim (fun h => RectangularH3.ClaudeAuto.XG144 _ _ _ st h) fun h307 =>
    (h307.elim (fun h => RectangularH3.ClaudeAuto.XG145 _ _ _ st h) fun h308 =>
    (h308.elim (fun h => RectangularH3.ClaudeAuto.XG146 _ _ _ st h) fun h309 =>
    (h309.elim (fun h => RectangularH3.ClaudeAuto.XG147 _ _ _ st h) fun h310 =>
    (h310.elim (fun h => RectangularH3.ClaudeAuto.XG148 _ _ _ st h) fun h311 =>
    (h311.elim (fun h => RectangularH3.ClaudeAuto.XG150 _ _ _ st h) fun h312 =>
    (h312.elim (fun h => RectangularH3.ClaudeAuto.XG151 _ _ _ st h) fun h313 =>
    (h313.elim (fun h => RectangularH3.ClaudeAuto.XG153 _ _ _ st h) fun h314 =>
    (h314.elim (fun h => RectangularH3.ClaudeAuto.XG154 _ _ _ st h) fun h315 =>
    (h315.elim (fun h => RectangularH3.ClaudeAuto.XG155 _ _ _ st h) fun h316 =>
    (h316.elim (fun h => RectangularH3.ClaudeAuto.XG156 _ _ _ st h) fun h317 =>
    (h317.elim (fun h => RectangularH3.ClaudeAuto.XG157 _ _ _ st h) fun h318 =>
    (h318.elim (fun h => RectangularH3.ClaudeAuto.XG158 _ _ _ st h) fun h319 =>
    (h319.elim (fun h => RectangularH3.ClaudeAuto.XG159 _ _ _ st h) fun h320 =>
    (h320.elim (fun h => RectangularH3.ClaudeAuto.XG160 _ _ _ st h) fun h321 =>
    (h321.elim (fun h => RectangularH3.ClaudeAuto.XG162 _ _ _ st h) fun h322 =>
    (h322.elim (fun h => RectangularH3.ClaudeAuto.XG163 _ _ _ st h) fun h323 =>
    (h323.elim (fun h => RectangularH3.ClaudeAuto.XG164 _ _ _ st h) fun h324 =>
    (h324.elim (fun h => RectangularH3.ClaudeAuto.XG165 _ _ _ st h) fun h325 =>
    (h325.elim (fun h => RectangularH3.ClaudeAuto.XG166 _ _ _ st h) fun h326 =>
    (h326.elim (fun h => RectangularH3.ClaudeAuto.XG167 _ _ _ st h) fun h327 =>
    (h327.elim (fun h => RectangularH3.ClaudeAuto.XG168 _ _ _ st h) fun h328 =>
    (h328.elim (fun h => RectangularH3.ClaudeAuto.XG169 _ _ _ st h) fun h329 =>
    (h329.elim (fun h => RectangularH3.ClaudeAuto.XG171 _ _ _ st h) fun h330 =>
    (h330.elim (fun h => RectangularH3.ClaudeAuto.XG172 _ _ _ st h) fun h331 =>
    (h331.elim (fun h => RectangularH3.ClaudeAuto.XG173 _ _ _ st h) fun h332 =>
    (h332.elim (fun h => RectangularH3.ClaudeAuto.XG174 _ _ _ st h) fun h333 =>
    (h333.elim (fun h => RectangularH3.ClaudeAuto.XG176 _ _ _ st h) fun h334 =>
    (h334.elim (fun h => RectangularH3.ClaudeAuto.XG177 _ _ _ st h) fun h335 =>
    (h335.elim (fun h => RectangularH3.ClaudeAuto.XG178 _ _ _ st h) fun h336 =>
    (h336.elim (fun h => RectangularH3.ClaudeAuto.XG179 _ _ _ st h) fun h337 =>
    (h337.elim (fun h => RectangularH3.ClaudeAuto.XG180 _ _ _ st h) fun h338 =>
    (h338.elim (fun h => RectangularH3.ClaudeAuto.XG182 _ _ _ st h) fun h339 =>
    (h339.elim (fun h => RectangularH3.ClaudeAuto.XG183 _ _ _ st h) fun h340 =>
    (h340.elim (fun h => RectangularH3.ClaudeAuto.XG184 _ _ _ st h) fun h341 =>
    (h341.elim (fun h => RectangularH3.ClaudeAuto.XG186 _ _ _ st h) fun h342 =>
    (h342.elim (fun h => RectangularH3.ClaudeAuto.XG187 _ _ _ st h) fun h343 =>
    (h343.elim (fun h => RectangularH3.ClaudeAuto.XG188 _ _ _ st h) fun h344 =>
    (h344.elim (fun h => RectangularH3.ClaudeAuto.XG189 _ _ _ st h) fun h345 =>
    (h345.elim (fun h => RectangularH3.ClaudeAuto.XG190 _ _ _ st h) fun h346 =>
    (h346.elim (fun h => RectangularH3.ClaudeAuto.XG191 _ _ _ st h) fun h347 =>
    (h347.elim (fun h => RectangularH3.ClaudeAuto.XG192 _ _ _ st h) fun h348 =>
    (h348.elim (fun h => RectangularH3.ClaudeAuto.XG193 _ _ _ st h) fun h349 =>
    (h349.elim (fun h => RectangularH3.ClaudeAuto.XG194 _ _ _ st h) fun h350 =>
    (h350.elim (fun h => RectangularH3.ClaudeAuto.XG195 _ _ _ st h) fun h351 =>
    (h351.elim (fun h => RectangularH3.ClaudeAuto.XG196 _ _ _ st h) fun h352 =>
    (h352.elim (fun h => RectangularH3.ClaudeAuto.XG197 _ _ _ st h) fun h353 =>
    (h353.elim (fun h => RectangularH3.ClaudeAuto.XG198 _ _ _ st h) fun h354 =>
    (h354.elim (fun h => RectangularH3.ClaudeAuto.XG199 _ _ _ st h) fun h355 =>
    (h355.elim (fun h => RectangularH3.ClaudeAuto.XG200 _ _ _ st h) fun h356 =>
    (h356.elim (fun h => RectangularH3.ClaudeAuto.XG201 _ _ _ st h) fun h357 =>
    (h357.elim (fun h => RectangularH3.ClaudeAuto.XG202 _ _ _ st h) fun h358 =>
    (h358.elim (fun h => RectangularH3.ClaudeAuto.XG203 _ _ _ st h) fun h359 =>
    (h359.elim (fun h => RectangularH3.ClaudeAuto.XG204 _ _ _ st h) fun h360 =>
    (h360.elim (fun h => RectangularH3.ClaudeAuto.XG205 _ _ _ st h) fun h361 =>
    (h361.elim (fun h => RectangularH3.ClaudeAuto.XG206 _ _ _ st h) fun h362 =>
    (h362.elim (fun h => RectangularH3.ClaudeAuto.XG207 _ _ _ st h) fun h363 =>
    (h363.elim (fun h => RectangularH3.ClaudeAuto.XG208 _ _ _ st h) fun h364 =>
    (h364.elim (fun h => RectangularH3.ClaudeAuto.XG209 _ _ _ st h) fun h365 =>
    (h365.elim (fun h => RectangularH3.ClaudeAuto.XG210 _ _ _ st h) fun h366 =>
    (h366.elim (fun h => RectangularH3.ClaudeAuto.XG211 _ _ _ st h) fun h367 =>
    (h367.elim (fun h => RectangularH3.ClaudeAuto.XG212 _ _ _ st h) fun h368 =>
    (h368.elim (fun h => RectangularH3.ClaudeAuto.XG213 _ _ _ st h) fun h369 =>
    (h369.elim (fun h => RectangularH3.ClaudeAuto.XG214 _ _ _ st h) fun h370 =>
    (h370.elim (fun h => RectangularH3.ClaudeAuto.XG215 _ _ _ st h) fun h371 =>
    (h371.elim (fun h => RectangularH3.ClaudeAuto.XG216 _ _ _ st h) fun h372 =>
    (h372.elim (fun h => RectangularH3.ClaudeAuto.XG217 _ _ _ st h) fun h373 =>
    (h373.elim (fun h => RectangularH3.ClaudeAuto.XG218 _ _ _ st h) fun h374 =>
    (h374.elim (fun h => RectangularH3.ClaudeAuto.XG219 _ _ _ st h) fun h375 =>
    (h375.elim (fun h => RectangularH3.ClaudeAuto.XG220 _ _ _ st h) fun h376 =>
    (h376.elim (fun h => RectangularH3.ClaudeAuto.XG221 _ _ _ st h) fun h377 =>
    (h377.elim (fun h => RectangularH3.ClaudeAuto.XG222 _ _ _ st h) fun h378 =>
    (h378.elim (fun h => RectangularH3.ClaudeAuto.XG223 _ _ _ st h) fun h379 =>
    (h379.elim (fun h => RectangularH3.ClaudeAuto.XG224 _ _ _ st h) fun h380 =>
    (h380.elim (fun h => RectangularH3.ClaudeAuto.XG225 _ _ _ st h) fun h381 =>
    (h381.elim (fun h => RectangularH3.ClaudeAuto.XG227 _ _ _ st h) fun h382 =>
    (h382.elim (fun h => RectangularH3.ClaudeAuto.XG228 _ _ _ st h) fun h383 =>
    (h383.elim (fun h => RectangularH3.ClaudeAuto.XG229 _ _ _ st h) fun h384 =>
    (h384.elim (fun h => RectangularH3.ClaudeAuto.XG230 _ _ _ st h) fun h385 =>
    (h385.elim (fun h => RectangularH3.ClaudeAuto.XG231 _ _ _ st h) fun h386 =>
    (h386.elim (fun h => RectangularH3.ClaudeAuto.XG232 _ _ _ st h) fun h387 =>
    (h387.elim (fun h => RectangularH3.ClaudeAuto.XG233 _ _ _ st h) fun h388 =>
    (h388.elim (fun h => RectangularH3.ClaudeAuto.XG234 _ _ _ st h) fun h389 =>
    (h389.elim (fun h => RectangularH3.ClaudeAuto.XG235 _ _ _ st h) fun h390 =>
    (h390.elim (fun h => RectangularH3.ClaudeAuto.XG236 _ _ _ st h) fun h391 =>
    (h391.elim (fun h => RectangularH3.ClaudeAuto.XG237 _ _ _ st h) fun h392 =>
    (h392.elim (fun h => RectangularH3.ClaudeAuto.XG238 _ _ _ st h) fun h393 =>
    (h393.elim (fun h => RectangularH3.ClaudeAuto.XG239 _ _ _ st h) fun h394 =>
    (h394.elim (fun h => RectangularH3.ClaudeAuto.XG240 _ _ _ st h) fun h395 =>
    (h395.elim (fun h => RectangularH3.ClaudeAuto.XG241 _ _ _ st h) fun h396 =>
    (h396.elim (fun h => RectangularH3.ClaudeAuto.XG242 _ _ _ st h) fun h397 =>
    (h397.elim (fun h => RectangularH3.ClaudeAuto.XG243 _ _ _ st h) fun h398 =>
    (h398.elim (fun h => RectangularH3.ClaudeAuto.XG244 _ _ _ st h) fun h399 =>
    (h399.elim (fun h => RectangularH3.ClaudeAuto.XG245 _ _ _ st h) fun h400 =>
    (h400.elim (fun h => RectangularH3.ClaudeAuto.XG246 _ _ _ st h) fun h401 =>
    (h401.elim (fun h => RectangularH3.ClaudeAuto.XG247 _ _ _ st h) fun h402 =>
    (h402.elim (fun h => RectangularH3.ClaudeAuto.XG249 _ _ _ st h) fun h403 =>
    (h403.elim (fun h => RectangularH3.ClaudeAuto.XG250 _ _ _ st h) fun h404 =>
    (h404.elim (fun h => RectangularH3.ClaudeAuto.XG251 _ _ _ st h) fun h405 =>
    (h405.elim (fun h => RectangularH3.ClaudeAuto.XG252 _ _ _ st h) fun h406 =>
    (h406.elim (fun h => RectangularH3.ClaudeAuto.XG253 _ _ _ st h) fun h407 =>
    (h407.elim (fun h => RectangularH3.ClaudeAuto.XG254 _ _ _ st h) fun h408 =>
    (h408.elim (fun h => RectangularH3.ClaudeAuto.XG255 _ _ _ st h) fun h409 =>
    (h409.elim (fun h => RectangularH3.ClaudeAuto.XG256 _ _ _ st h) fun h410 =>
    (h410.elim (fun h => RectangularH3.ClaudeAuto.XG257 _ _ _ st h) fun h411 =>
    (h411.elim (fun h => RectangularH3.ClaudeAuto.XG258 _ _ _ st h) fun h412 =>
    (h412.elim (fun h => RectangularH3.ClaudeAuto.XG259 _ _ _ st h) fun h413 =>
    (h413.elim (fun h => RectangularH3.ClaudeAuto.XG260 _ _ _ st h) fun h414 =>
    (h414.elim (fun h => RectangularH3.ClaudeAuto.XG261 _ _ _ st h) fun h415 =>
    (h415.elim (fun h => RectangularH3.ClaudeAuto.XG262 _ _ _ st h) fun h416 =>
    (h416.elim (fun h => RectangularH3.ClaudeAuto.XG263 _ _ _ st h) fun h417 =>
    (h417.elim (fun h => RectangularH3.ClaudeAuto.XG264 _ _ _ st h) fun h418 =>
    (h418.elim (fun h => RectangularH3.ClaudeAuto.XG265 _ _ _ st h) fun h419 =>
    (h419.elim (fun h => RectangularH3.ClaudeAuto.XG266 _ _ _ st h) fun h420 =>
    (h420.elim (fun h => RectangularH3.ClaudeAuto.XG267 _ _ _ st h) fun h421 =>
    (h421.elim (fun h => RectangularH3.ClaudeAuto.XG268 _ _ _ st h) fun h422 =>
    (h422.elim (fun h => RectangularH3.ClaudeAuto.XG269 _ _ _ st h) fun h423 =>
    (h423.elim (fun h => RectangularH3.ClaudeAuto.XG270 _ _ _ st h) fun h424 =>
    (h424.elim (fun h => RectangularH3.ClaudeAuto.XG271 _ _ _ st h) fun h425 =>
    (h425.elim (fun h => RectangularH3.ClaudeAuto.XG272 _ _ _ st h) fun h426 =>
    (h426.elim (fun h => RectangularH3.ClaudeAuto.XG273 _ _ _ st h) fun h427 =>
    (h427.elim (fun h => RectangularH3.ClaudeAuto.XG274 _ _ _ st h) fun h428 =>
    (h428.elim (fun h => RectangularH3.ClaudeAuto.XG275 _ _ _ st h) fun h429 =>
    (h429.elim (fun h => RectangularH3.ClaudeAuto.XG276 _ _ _ st h) fun h430 =>
    (h430.elim (fun h => RectangularH3.ClaudeAuto.XG277 _ _ _ st h) fun h431 =>
    (h431.elim (fun h => RectangularH3.ClaudeAuto.XG279 _ _ _ st h) fun h432 =>
    (h432.elim (fun h => RectangularH3.ClaudeAuto.XG280 _ _ _ st h) fun h433 =>
    (h433.elim (fun h => RectangularH3.ClaudeAuto.XG281 _ _ _ st h) fun h434 =>
    (h434.elim (fun h => RectangularH3.ClaudeAuto.XG282 _ _ _ st h) fun h435 =>
    (h435.elim (fun h => RectangularH3.ClaudeAuto.XG283 _ _ _ st h) fun h436 =>
    (h436.elim (fun h => RectangularH3.ClaudeAuto.XG284 _ _ _ st h) fun h437 =>
    (h437.elim (fun h => RectangularH3.ClaudeAuto.XG287 _ _ _ st h) fun h438 =>
    (h438.elim (fun h => RectangularH3.ClaudeAuto.XG288 _ _ _ st h) fun h439 =>
    (h439.elim (fun h => RectangularH3.ClaudeAuto.XG290 _ _ _ st h) fun h440 =>
    (h440.elim (fun h => RectangularH3.ClaudeAuto.XG291 _ _ _ st h) fun h441 =>
    (h441.elim (fun h => RectangularH3.ClaudeAuto.XG292 _ _ _ st h) fun h442 =>
    (h442.elim (fun h => RectangularH3.ClaudeAuto.XG293 _ _ _ st h) fun h443 =>
    (h443.elim (fun h => RectangularH3.ClaudeAuto.XG294 _ _ _ st h) fun h444 =>
    (h444.elim (fun h => RectangularH3.ClaudeAuto.XG295 _ _ _ st h) fun h445 =>
    (h445.elim (fun h => RectangularH3.ClaudeAuto.XG296 _ _ _ st h) fun h446 =>
    (h446.elim (fun h => RectangularH3.ClaudeAuto.XG297 _ _ _ st h) fun h447 =>
    (h447.elim (fun h => RectangularH3.ClaudeAuto.XG298 _ _ _ st h) fun h448 =>
    (h448.elim (fun h => RectangularH3.ClaudeAuto.XG299 _ _ _ st h) fun h449 =>
    (h449.elim (fun h => RectangularH3.ClaudeAuto.XG300 _ _ _ st h) fun h450 =>
    (h450.elim (fun h => RectangularH3.ClaudeAuto.XG301 _ _ _ st h) fun h451 =>
    (h451.elim (fun h => RectangularH3.ClaudeAuto.XG302 _ _ _ st h) fun h452 =>
    (h452.elim (fun h => RectangularH3.ClaudeAuto.XG303 _ _ _ st h) fun h453 =>
    (h453.elim (fun h => RectangularH3.ClaudeAuto.XG304 _ _ _ st h) fun h454 =>
    (h454.elim (fun h => RectangularH3.ClaudeAuto.XG305 _ _ _ st h) fun h455 =>
    (h455.elim (fun h => RectangularH3.ClaudeAuto.XG306 _ _ _ st h) fun h456 =>
    (h456.elim (fun h => RectangularH3.ClaudeAuto.XG307 _ _ _ st h) fun h457 =>
    (h457.elim (fun h => RectangularH3.ClaudeAuto.XG308 _ _ _ st h) fun h458 =>
    (h458.elim (fun h => RectangularH3.ClaudeAuto.XG309 _ _ _ st h) fun h459 =>
    (h459.elim (fun h => RectangularH3.ClaudeAuto.XG310 _ _ _ st h) fun h460 =>
    (h460.elim (fun h => RectangularH3.ClaudeAuto.XG311 _ _ _ st h) fun h461 =>
    (h461.elim (fun h => RectangularH3.ClaudeAuto.XG312 _ _ _ st h) fun h462 =>
    (h462.elim (fun h => RectangularH3.ClaudeAuto.XG313 _ _ _ st h) fun h463 =>
    (h463.elim (fun h => RectangularH3.ClaudeAuto.XG314 _ _ _ st h) fun h464 =>
    (h464.elim (fun h => RectangularH3.ClaudeAuto.XG315 _ _ _ st h) fun h465 =>
    (h465.elim (fun h => RectangularH3.ClaudeAuto.XG316 _ _ _ st h) fun h466 =>
    (h466.elim (fun h => RectangularH3.ClaudeAuto.XG317 _ _ _ st h) fun h467 =>
    (h467.elim (fun h => RectangularH3.ClaudeAuto.XG318 _ _ _ st h) fun h468 =>
    (h468.elim (fun h => RectangularH3.ClaudeAuto.XG319 _ _ _ st h) fun h469 =>
    (h469.elim (fun h => RectangularH3.ClaudeAuto.XG320 _ _ _ st h) fun h470 =>
    (h470.elim (fun h => RectangularH3.ClaudeAuto.XG321 _ _ _ st h) fun h471 =>
    (h471.elim (fun h => RectangularH3.ClaudeAuto.XG322 _ _ _ st h) fun h472 =>
    (h472.elim (fun h => RectangularH3.ClaudeAuto.XG323 _ _ _ st h) fun h473 =>
    (h473.elim (fun h => RectangularH3.ClaudeAuto.XG324 _ _ _ st h) fun h474 =>
    (h474.elim (fun h => RectangularH3.ClaudeAuto.XG325 _ _ _ st h) fun h475 =>
    (h475.elim (fun h => RectangularH3.ClaudeAuto.XG326 _ _ _ st h) fun h476 =>
    (h476.elim (fun h => RectangularH3.ClaudeAuto.XG327 _ _ _ st h) fun h477 =>
    (h477.elim (fun h => RectangularH3.ClaudeAuto.XG328 _ _ _ st h) fun h478 =>
    (h478.elim (fun h => RectangularH3.ClaudeAuto.XG329 _ _ _ st h) fun h479 =>
    (h479.elim (fun h => RectangularH3.ClaudeAuto.XG330 _ _ _ st h) fun h480 =>
    (h480.elim (fun h => RectangularH3.ClaudeAuto.XG331 _ _ _ st h) fun h481 =>
    (h481.elim (fun h => RectangularH3.ClaudeAuto.XG332 _ _ _ st h) fun h482 =>
    (h482.elim (fun h => RectangularH3.ClaudeAuto.XG333 _ _ _ st h) fun h483 =>
    (h483.elim (fun h => RectangularH3.ClaudeAuto.XG334 _ _ _ st h) fun h484 =>
    (h484.elim (fun h => RectangularH3.ClaudeAuto.XG335 _ _ _ st h) fun h485 =>
    (h485.elim (fun h => RectangularH3.ClaudeAuto.XG336 _ _ _ st h) fun h486 =>
    (h486.elim (fun h => RectangularH3.ClaudeAuto.XG337 _ _ _ st h) fun h487 =>
    (h487.elim (fun h => RectangularH3.ClaudeAuto.XG338 _ _ _ st h) fun h488 =>
    (h488.elim (fun h => RectangularH3.ClaudeAuto.XG340 _ _ _ st h) fun h489 =>
    (h489.elim (fun h => RectangularH3.ClaudeAuto.XG341 _ _ _ st h) fun h490 =>
    (h490.elim (fun h => RectangularH3.ClaudeAuto.XG342 _ _ _ st h) fun h491 =>
    (h491.elim (fun h => RectangularH3.ClaudeAuto.XG343 _ _ _ st h) fun h492 =>
    (h492.elim (fun h => RectangularH3.ClaudeAuto.XG344 _ _ _ st h) fun h493 =>
    (h493.elim (fun h => RectangularH3.ClaudeAuto.XG345 _ _ _ st h) fun h494 =>
    (h494.elim (fun h => RectangularH3.ClaudeAuto.XG346 _ _ _ st h) fun h495 =>
    (h495.elim (fun h => RectangularH3.ClaudeAuto.XG347 _ _ _ st h) fun h496 =>
    (h496.elim (fun h => RectangularH3.ClaudeAuto.XG348 _ _ _ st h) fun h497 =>
    (h497.elim (fun h => RectangularH3.ClaudeAuto.XG349 _ _ _ st h) fun h498 =>
    (h498.elim (fun h => RectangularH3.ClaudeAuto.XG350 _ _ _ st h) fun h499 =>
    (h499.elim (fun h => RectangularH3.ClaudeAuto.XG351 _ _ _ st h) fun h500 =>
    (h500.elim (fun h => RectangularH3.ClaudeAuto.XG352 _ _ _ st h) fun h501 =>
    (h501.elim (fun h => RectangularH3.ClaudeAuto.XG353 _ _ _ st h) fun h502 =>
    (h502.elim (fun h => RectangularH3.ClaudeAuto.XG354 _ _ _ st h) fun h503 =>
    (h503.elim (fun h => RectangularH3.ClaudeAuto.XG356 _ _ _ st h) fun h504 =>
    (h504.elim (fun h => RectangularH3.ClaudeAuto.XG357 _ _ _ st h) fun h505 =>
    (h505.elim (fun h => RectangularH3.ClaudeAuto.XG358 _ _ _ st h) fun h506 =>
    (h506.elim (fun h => RectangularH3.ClaudeAuto.XG359 _ _ _ st h) fun h507 =>
    (h507.elim (fun h => RectangularH3.ClaudeAuto.XG360 _ _ _ st h) fun h508 =>
    (h508.elim (fun h => RectangularH3.ClaudeAuto.XG361 _ _ _ st h) fun h509 =>
    (h509.elim (fun h => RectangularH3.ClaudeAuto.XG362 _ _ _ st h) fun h510 =>
    (h510.elim (fun h => RectangularH3.ClaudeAuto.XG363 _ _ _ st h) fun h511 =>
    (h511.elim (fun h => RectangularH3.ClaudeAuto.XG364 _ _ _ st h) fun h512 =>
    (h512.elim (fun h => RectangularH3.ClaudeAuto.XG365 _ _ _ st h) fun h513 =>
    (h513.elim (fun h => RectangularH3.ClaudeAuto.XG366 _ _ _ st h) fun h514 =>
    (h514.elim (fun h => RectangularH3.ClaudeAuto.XG368 _ _ _ st h) fun h515 =>
    (h515.elim (fun h => RectangularH3.ClaudeAuto.XG369 _ _ _ st h) fun h516 =>
    (h516.elim (fun h => RectangularH3.ClaudeAuto.XG370 _ _ _ st h) fun h517 =>
    (h517.elim (fun h => RectangularH3.ClaudeAuto.XG371 _ _ _ st h) fun h518 =>
    (h518.elim (fun h => RectangularH3.ClaudeAuto.XG372 _ _ _ st h) fun h519 =>
    (h519.elim (fun h => RectangularH3.ClaudeAuto.XG373 _ _ _ st h) fun h520 =>
    (h520.elim (fun h => RectangularH3.ClaudeAuto.XG374 _ _ _ st h) fun h521 =>
    (h521.elim (fun h => RectangularH3.ClaudeAuto.XG375 _ _ _ st h) fun h522 =>
    (h522.elim (fun h => RectangularH3.ClaudeAuto.XG376 _ _ _ st h) fun h523 =>
    (h523.elim (fun h => RectangularH3.ClaudeAuto.XG377 _ _ _ st h) fun h524 =>
    (h524.elim (fun h => RectangularH3.ClaudeAuto.XG378 _ _ _ st h) fun h525 =>
    (h525.elim (fun h => RectangularH3.ClaudeAuto.XG379 _ _ _ st h) fun h526 =>
    (h526.elim (fun h => RectangularH3.ClaudeAuto.XG380 _ _ _ st h) fun h527 =>
    (h527.elim (fun h => RectangularH3.ClaudeAuto.XG381 _ _ _ st h) fun h528 =>
    (h528.elim (fun h => RectangularH3.ClaudeAuto.XG382 _ _ _ st h) fun h529 =>
    (h529.elim (fun h => RectangularH3.ClaudeAuto.XG383 _ _ _ st h) fun h530 =>
    (h530.elim (fun h => RectangularH3.ClaudeAuto.XG384 _ _ _ st h) fun h531 =>
    (h531.elim (fun h => RectangularH3.ClaudeAuto.XG385 _ _ _ st h) fun h532 =>
    (h532.elim (fun h => RectangularH3.ClaudeAuto.XG386 _ _ _ st h) fun h533 =>
    (h533.elim (fun h => RectangularH3.ClaudeAuto.XG387 _ _ _ st h) fun h534 =>
    (h534.elim (fun h => RectangularH3.ClaudeAuto.XG388 _ _ _ st h) fun h535 =>
    (h535.elim (fun h => RectangularH3.ClaudeAuto.XG389 _ _ _ st h) fun h536 =>
    (h536.elim (fun h => RectangularH3.ClaudeAuto.XG390 _ _ _ st h) fun h537 =>
    (h537.elim (fun h => RectangularH3.ClaudeAuto.XG391 _ _ _ st h) fun h538 =>
    (h538.elim (fun h => RectangularH3.ClaudeAuto.XG392 _ _ _ st h) fun h539 =>
    (h539.elim (fun h => RectangularH3.ClaudeAuto.XG393 _ _ _ st h) fun h540 =>
    (h540.elim (fun h => RectangularH3.ClaudeAuto.XG394 _ _ _ st h) fun h541 =>
    (h541.elim (fun h => RectangularH3.ClaudeAuto.XG395 _ _ _ st h) fun h542 =>
    (h542.elim (fun h => RectangularH3.ClaudeAuto.XG396 _ _ _ st h) fun h543 =>
    (h543.elim (fun h => RectangularH3.ClaudeAuto.XG397 _ _ _ st h) fun h544 =>
    (h544.elim (fun h => RectangularH3.ClaudeAuto.XG398 _ _ _ st h) fun h545 =>
    (h545.elim (fun h => RectangularH3.ClaudeAuto.XG399 _ _ _ st h) fun h546 =>
    (h546.elim (fun h => RectangularH3.ClaudeAuto.XG400 _ _ _ st h) fun h547 =>
    (h547.elim (fun h => RectangularH3.ClaudeAuto.XG401 _ _ _ st h) fun h548 =>
    (h548.elim (fun h => RectangularH3.ClaudeAuto.XG402 _ _ _ st h) fun h549 =>
    (h549.elim (fun h => RectangularH3.ClaudeAuto.XG403 _ _ _ st h) fun h550 =>
    (h550.elim (fun h => RectangularH3.ClaudeAuto.XG404 _ _ _ st h) fun h551 =>
    (h551.elim (fun h => RectangularH3.ClaudeAuto.XG405 _ _ _ st h) fun h552 =>
    (h552.elim (fun h => RectangularH3.ClaudeAuto.XG406 _ _ _ st h) fun h553 =>
    (h553.elim (fun h => RectangularH3.ClaudeAuto.XG407 _ _ _ st h) fun h554 =>
    (h554.elim (fun h => RectangularH3.ClaudeAuto.XG408 _ _ _ st h) fun h555 =>
    (h555.elim (fun h => RectangularH3.ClaudeAuto.XG410 _ _ _ st h) fun h556 =>
    (h556.elim (fun h => RectangularH3.ClaudeAuto.XG412 _ _ _ st h) fun h557 =>
    (h557.elim (fun h => RectangularH3.ClaudeAuto.XG413 _ _ _ st h) fun h558 =>
    (h558.elim (fun h => RectangularH3.ClaudeAuto.XG414 _ _ _ st h) fun h559 =>
    (h559.elim (fun h => RectangularH3.ClaudeAuto.XG415 _ _ _ st h) fun h560 =>
    (h560.elim (fun h => RectangularH3.ClaudeAuto.XG417 _ _ _ st h) fun h561 =>
    (h561.elim (fun h => RectangularH3.ClaudeAuto.XG418 _ _ _ st h) fun h562 =>
    (h562.elim (fun h => RectangularH3.ClaudeAuto.XG419 _ _ _ st h) fun h563 =>
    (h563.elim (fun h => RectangularH3.ClaudeAuto.XG420 _ _ _ st h) fun h564 =>
    (h564.elim (fun h => RectangularH3.ClaudeAuto.XG421 _ _ _ st h) fun h565 =>
    (h565.elim (fun h => RectangularH3.ClaudeAuto.XG422 _ _ _ st h) fun h566 =>
    (h566.elim (fun h => RectangularH3.ClaudeAuto.XG423 _ _ _ st h) fun h567 =>
    (h567.elim (fun h => RectangularH3.ClaudeAuto.XG424 _ _ _ st h) fun h568 =>
    (h568.elim (fun h => RectangularH3.ClaudeAuto.XG425 _ _ _ st h) fun h569 =>
    (h569.elim (fun h => RectangularH3.ClaudeAuto.XG426 _ _ _ st h) fun h570 =>
    (h570.elim (fun h => RectangularH3.ClaudeAuto.XG427 _ _ _ st h) fun h571 =>
    (h571.elim (fun h => RectangularH3.ClaudeAuto.XG428 _ _ _ st h) fun h572 =>
    (h572.elim (fun h => RectangularH3.ClaudeAuto.XG429 _ _ _ st h) fun h573 =>
    (h573.elim (fun h => RectangularH3.ClaudeAuto.XG430 _ _ _ st h) fun h574 =>
    (h574.elim (fun h => RectangularH3.ClaudeAuto.XG431 _ _ _ st h) fun h575 =>
    (h575.elim (fun h => RectangularH3.ClaudeAuto.XG432 _ _ _ st h) fun h576 =>
    (h576.elim (fun h => RectangularH3.ClaudeAuto.XG433 _ _ _ st h) fun h577 =>
    (h577.elim (fun h => RectangularH3.ClaudeAuto.XG435 _ _ _ st h) fun h578 =>
    (h578.elim (fun h => RectangularH3.ClaudeAuto.XG436 _ _ _ st h) fun h579 =>
    (h579.elim (fun h => RectangularH3.ClaudeAuto.XG437 _ _ _ st h) fun h580 =>
    (h580.elim (fun h => RectangularH3.ClaudeAuto.XG439 _ _ _ st h) fun h581 =>
    (h581.elim (fun h => RectangularH3.ClaudeAuto.XG440 _ _ _ st h) fun h582 =>
    (h582.elim (fun h => RectangularH3.ClaudeAuto.XG441 _ _ _ st h) fun h583 =>
    (h583.elim (fun h => RectangularH3.ClaudeAuto.XG442 _ _ _ st h) fun h584 =>
    (h584.elim (fun h => RectangularH3.ClaudeAuto.XG443 _ _ _ st h) fun h585 =>
    (h585.elim (fun h => RectangularH3.ClaudeAuto.XG444 _ _ _ st h) fun h586 =>
    (h586.elim (fun h => RectangularH3.ClaudeAuto.XG445 _ _ _ st h) fun h587 =>
    (h587.elim (fun h => RectangularH3.ClaudeAuto.XG446 _ _ _ st h) fun h588 =>
    (h588.elim (fun h => RectangularH3.ClaudeAuto.XG447 _ _ _ st h) fun h589 =>
    (h589.elim (fun h => RectangularH3.ClaudeAuto.XG448 _ _ _ st h) fun h590 =>
    (h590.elim (fun h => RectangularH3.ClaudeAuto.XG449 _ _ _ st h) fun h591 =>
    (h591.elim (fun h => RectangularH3.ClaudeAuto.XG450 _ _ _ st h) fun h592 =>
    (h592.elim (fun h => RectangularH3.ClaudeAuto.XG451 _ _ _ st h) fun h593 =>
    (h593.elim (fun h => RectangularH3.ClaudeAuto.XG453 _ _ _ st h) fun h594 =>
    (h594.elim (fun h => RectangularH3.ClaudeAuto.XG454 _ _ _ st h) fun h595 =>
    (h595.elim (fun h => RectangularH3.ClaudeAuto.XG455 _ _ _ st h) fun h596 =>
    (h596.elim (fun h => RectangularH3.ClaudeAuto.XG456 _ _ _ st h) fun h597 =>
    (h597.elim (fun h => RectangularH3.ClaudeAuto.XG457 _ _ _ st h) fun h598 =>
    (h598.elim (fun h => RectangularH3.ClaudeAuto.XG458 _ _ _ st h) fun h599 =>
    (h599.elim (fun h => RectangularH3.ClaudeAuto.XG459 _ _ _ st h) fun h600 =>
    (h600.elim (fun h => RectangularH3.ClaudeAuto.XG460 _ _ _ st h) fun h601 =>
    (h601.elim (fun h => RectangularH3.ClaudeAuto.XG461 _ _ _ st h) fun h602 =>
    (h602.elim (fun h => RectangularH3.ClaudeAuto.XG462 _ _ _ st h) fun h603 =>
    (h603.elim (fun h => RectangularH3.ClaudeAuto.XG463 _ _ _ st h) fun h604 =>
    (h604.elim (fun h => RectangularH3.ClaudeAuto.XG464 _ _ _ st h) fun h605 =>
    (h605.elim (fun h => RectangularH3.ClaudeAuto.XG465 _ _ _ st h) fun h606 =>
    (h606.elim (fun h => RectangularH3.ClaudeAuto.XG466 _ _ _ st h) fun h607 =>
    (h607.elim (fun h => RectangularH3.ClaudeAuto.XG467 _ _ _ st h) fun h608 =>
    (h608.elim (fun h => RectangularH3.ClaudeAuto.XG468 _ _ _ st h) fun h609 =>
    (h609.elim (fun h => RectangularH3.ClaudeAuto.XG469 _ _ _ st h) fun h610 =>
    (h610.elim (fun h => RectangularH3.ClaudeAuto.XG470 _ _ _ st h) fun h611 =>
    (h611.elim (fun h => RectangularH3.ClaudeAuto.XG471 _ _ _ st h) fun h612 =>
    (h612.elim (fun h => RectangularH3.ClaudeAuto.XG472 _ _ _ st h) fun h613 =>
    (h613.elim (fun h => RectangularH3.ClaudeAuto.XG473 _ _ _ st h) fun h614 =>
    (h614.elim (fun h => RectangularH3.ClaudeAuto.XG474 _ _ _ st h) fun h615 =>
    (h615.elim (fun h => RectangularH3.ClaudeAuto.XG475 _ _ _ st h) fun h616 =>
    (h616.elim (fun h => RectangularH3.ClaudeAuto.XG476 _ _ _ st h) fun h617 =>
    (h617.elim (fun h => RectangularH3.ClaudeAuto.XG477 _ _ _ st h) fun h618 =>
    (h618.elim (fun h => RectangularH3.ClaudeAuto.XG478 _ _ _ st h) fun h619 =>
    (h619.elim (fun h => RectangularH3.ClaudeAuto.XG479 _ _ _ st h) fun h620 =>
    (h620.elim (fun h => RectangularH3.ClaudeAuto.XG481 _ _ _ st h) fun h621 =>
    (h621.elim (fun h => RectangularH3.ClaudeAuto.XG482 _ _ _ st h) fun h622 =>
    (h622.elim (fun h => RectangularH3.ClaudeAuto.XG483 _ _ _ st h) fun h623 =>
    (h623.elim (fun h => RectangularH3.ClaudeAuto.XG484 _ _ _ st h) fun h624 =>
    (h624.elim (fun h => RectangularH3.ClaudeAuto.XG485 _ _ _ st h) fun h625 =>
    (h625.elim (fun h => RectangularH3.ClaudeAuto.XG486 _ _ _ st h) fun h626 =>
    (h626.elim (fun h => RectangularH3.ClaudeAuto.XG487 _ _ _ st h) fun h627 =>
    (h627.elim (fun h => RectangularH3.ClaudeAuto.XG488 _ _ _ st h) fun h628 =>
    RectangularH3.ClaudeAuto.XG489 _ _ _ st h628))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- Remove every format closed by the second absorbed batch. -/
def after1329 (S:Scope) : Scope := rest1160 bandAuto2 (after1328 S)

/-- R is equivalent to the port on `after1329 S`, with no hypothesis. -/
theorem r1329 : secondPort1113 (after1267 S) ↔ secondPort1113 (after1329 S) :=
  r1328.trans (portRest (fun st p _=>gridAuto2 st p))

#print axioms r1329
end RectangularH3.ClaudeU2
