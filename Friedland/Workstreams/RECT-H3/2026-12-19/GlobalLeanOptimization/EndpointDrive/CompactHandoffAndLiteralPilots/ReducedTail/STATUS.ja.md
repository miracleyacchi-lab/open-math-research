# LOWDEFICIT / THIRD の reduced tail

BAND、第三ギャップとは別。元の finite マニフェストを MASTER 3 の a≥13,c≥L+5 に切り、既存 full interval が対象の normal/positive/divisible を除き、c>x の尾を展開。638形式の正本を保存した（列は a,b,c,R,T,v,divisor、R/c=T/v は既約）。v=2,3,4 は275/250/113。整除定理への実 consumer 28形式をLeanで生成（検証待ちはKに計上しない）。

残り610形式を広い double-centre や多中心の場合へ送る必要はない。c=v*g,R=T*g, かつ臨界性から 0≤R*L-c*E<L+c。g>0で割ると T*L < v*E+v+L/g。c>Lより L/g<v、従って T*L < v*(E+2) ≤12*b+8 <13*L（a≥13）。ゆえに T<13≤a。すべて既存 G59-R 単中心幾何の射程内。既存紙面の出典は fc4491b… / 2026-12-15/single-centre-cyclic-flow-all-small-numerators/PROOF.md §2–6。その実単中心フローと核の構成をLeanに移すまでは残り610の無条件格子証明にはならない。紙面から既に確定した削減であり、実装時に二中心の新証明を探す必要はない。
