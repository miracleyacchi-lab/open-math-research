# 旧D2 cutの第一軸条件を、実幾何の q 条件に戻す

既受理 RectangularH3.AxisGraph.marked_direct_two は4≤a≤b、
a*b=R+(L+2)、4≤q、2q≤L、同じ物理ラベルの抽出を受け取り、
当該二法線 chart の実 Direct 証人を返す。直前の strict_two_grid
では13≤aが q=floor(L/2)≥4 を供給するだけだった。
今回の strict_two_grid_width_2320 では 8≤L から同じ q 条件を供給し、
既受理積配置、slot_colour_three、共通ラベル、Packing.span_of_direct、
元 GridSpan を再検証せずに同じ型で消費した。

新しい hit は 8≤L、E=L+2、および
  (R−c)(L mod 2) ≤ R L−E c
の三条件。そのうち削ったのは幾何と無関係な第一軸下限 13 のみ。
Strict、rank差、全剰余、正確な余裕を落とさない。
公式受理:
  RectangularH3.Backwards107.official_after_small_second_2320 :
    H3Exact ↔ Ends scopeAfterSmallSecond2320
  scopeAfterSmallSecond2320 = afterHit scopeAfterAdaptiveRemainder2258 smallSecondActualHit2320
P28の累積根を直接消費、旧D8・適応予備枠・P27・P28を全部保持。
Strict 4.699秒、peak 3,174,628KiB。独立K1.955秒、peak 2,728,076KiB。
許容公理は propext、Classical.choice、Quot.sound のみ。

P28の strict_remainder の原始 strict_grid も確認した:
d≥3、2≤q、d*q≤L、c≤(R−c)*q。自然数の単調性から最大q=floor(L/d)以上に
広がらない。この条件はP28の整数余裕条件の再表現であり、別の cut としない。
特に strict_dvd は同じ strict_remainder を消費し、剰余零を二重に除外しない。

非空の確認:
  small_second_5_7_19_live_p28_2320 :
    Strict 5 7 19 ∧ scopeAfterAdaptiveRemainder2258 5 7 19 ∧
      Cap scopeAfterAdaptiveRemainder2258 5 7 19
  small_second_5_7_19_grid_2320 : GridSpan 5 7 19 23
と実 hit を受理した。L=10、E=12、R=23、σ=2、L mod 2=0。
P27の奇数枝に入らず、13≤aの旧整数枝も対象外。P28のd≥3にも入らない。
旧残存範囲を数値から想定せず、実旧ScopeとCapをLeanで証明した。
BAND/G29両点が新Scopeに残ることも同モジュールで合格。
Strict 5.504秒、peak 3,203,196KiB。独立K2.099秒、peak 2,729,728KiB。
すべて許容公理のみ。除外の全件数は数えていない。

再現: 既受理 P28 と P25 の正規 K 投影を復元し、入力ピンと
STRICT-LEAN-PATH、K-LEAN-PATHの順を守る。replay-group.sh は共通flock、
4,450,000KiB床、22/17秒、-j1 -M3350、warningAsErrorを保持する。

残存算術の照合も Strict 5.620秒（3,185,268KiB）、独立K2.010秒
（2,728,400KiB）、許容3公理で合格。P28SmallArithmetic2320.lean参照。
元の Cap full を保持し、内部右端 c+1<Upper でのみ σ<E。
P28の大きい欠損の補集合では該当整数余裕不成立。P29の第二欠損で
a≥9 なら b=a+1、Lは奇数、σ<R−c。この残存条件の導出は未被覆枝の
幾何証明ではない。P29の追加公式除外以外は主張していない。
