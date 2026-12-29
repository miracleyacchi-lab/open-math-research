長方形 H3 U4　全ての未被覆域を有限の範囲に限定
親 Range742　ec59b57883b33ac27c1b21623c9e31e0f9985024
L=a+b−2、R=expected a b c、E=ab−R。以下の定理はすべて RectangularH3.Upper.Ridge 内。
big749　Strict a b c、48≤a、L+5≤c、1000L≤E なら GridSpan a b c R。順位区間の右端、他の除外判定、外部の証人は必要ない。
reduced749　任意の Scope P で RootPortFourth198 P と RootPortFourth198 (final749 P) が同値。official749 は有限範囲の補集合を元の U4 の型で証明。P には Unified269.fourth をそのまま代入できる。
cap749　元の U4 で必要な 48≤a≤b の下で有限範囲なら a≤20999、b≤4032063、c≤89167319。これは各上限の直積を調べる必要があるという意味ではない。box742、8L<E<1000L、元の右端と非該当条件が同時に必要。残った範囲内の全件検査は未完了。

方法
第24版 §8.112〜8.115 の式(49)(50)、標点の割当て、実際の同時指定の既存の Lean 証明を利用。Peak743 は小幅で D の下限を代入した際に差の二乗を保持し、負になり得る一次係数を平方完成で吸収。Rate744 は各幅の整数の必要条件を一括で否定する。Plain745 は低い列だけの場合に不足分を列ごとに控除し、空の全方向集合で Plan を作る。Cost746、Plan747 は高い列がある場合の平衡配分との併用を証明。Price748 は同じ標点で大幅と小幅の評価を両立させる。
内部計算では s=⌊(E+60)/L⌋、j は s+2 または s+3。13s² と 10b、100E と 100sL+77b の大小で選ぶ。+60 は下限 c≥2L−54 での端数に備えたもので、定理の E は元のまま。

検査
Lean 4.33.1、独立 leanchecker、最終4定理の #print axioms は propext、Classical.choice、Quot.sound のみ。ZIP番号順に結合して whole.sha256 を照合、展開後 bash replay749.sh <Range742までの作業ディレクトリ>。
