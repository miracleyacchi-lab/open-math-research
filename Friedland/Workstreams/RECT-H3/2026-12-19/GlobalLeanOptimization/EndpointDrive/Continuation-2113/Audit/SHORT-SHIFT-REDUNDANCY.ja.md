# 配送候補から除いた重複範囲（2113）
- 元AllFour: h3-publish-1702/Verified/Relink/OfficialAfterThirdAllFour.lean の thirdAllFourHitNext := c=a+b+1 ∧ (a=4 ∨ expected a b c=(a*(2*b+3))⌈/⌉4)。偶数b=2m, c=2m+a+1で proposed h=(3a+3)/4 は a*m+h=(a*(2*(2*m)+3)+3)/4。よって exact rank gate の t=3 は既受理の祖先Hit内部。新たな幾何／公式除外として検証しない。
- 元Spare: MidSpareCritical.lean の Packet.Multi.Spare.Slice a b c r := b*c≤r+(r/a)*L b c。t=0のb=2m,c=a+2m−2,R=amは等号。a偶数,b奇数なら第一二軸の対称候補を既祖先の条件で扱う。両奇数のt=0について一般空性を主張しない。
- t=4のb=2m−2,c=a+2m,R=amは同じSliceの右辺−左辺=2a、したがって既Spare対象。奇数bのt=4全域をこれで除外することはできない。
- 上記は旧受理定義に対する算術上の重複判断であり、このメモを新規Lean受理票または新規切断として数えない。
- t=1の不足ランク h=R−am に対して4h<aならば全a個の連続4owner被覆は不可能（全巡回窓の総和4h）。同じ単一shiftの条件を勝手に弱めず、複数ドナーを用いる実配送 compiler に切替。a=9のm=5,…,12について幅1の4送信元を分割し、g=2へ余り合計10を送る実候補を構築。全受理の有無は実receiptを参照。
