# 二整数の中央桁用・全桁キャリー上界

spacedLeft と spacedRight の多項式積の任意係数を扱う
RectangularH3.Krylov.spaced_mul_coeff_le1312。
L ≥ 2*n−1 のもと、係数tに寄与する外添字 (i,j) は高々一組。
固定した片方の内添字に対応するもう一方は高々一個なので、
係数は最大 n*M²。n=0や寄与なしは和が空または零。
中央桁だけでなく全桁の上界を証明したため、非中央桁からの
キャリーで中央値が汚れる心配がない。証跡はCOMMAND-CHAIN-RECEIPTのとおり。
全桁の個々の不等式を証明書として再生成しない。

RectangularH3.Krylov.spaced_central_zmod_of_uniform_bounds1312 は
この上界を二入力単一乗算・中央桁専用の既合格検査へ接続。
計算する物理成分の0..M読み戻し、中央桁ごとの余り/商上界、
定数幅、D=pQ+Rの実整数等式を要求し、非中央位置の余り/商は入力不要。
Strict 2.022秒 / 2,372,876 KiB、独立 3.331秒 / 2,060,104 KiB、
標準3公理。これは汎用健全性の受理で、今回の実D8/BANDタイルで
時刻を計測したものは行パック経路。二入力経路の実性能は未測定。

RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_checked_left_inverse1312
は実選択pivotとQの等式、検査済みL*Q=I、Q*N_top=−A_F、自由座標I
だけを用いて元の核→Nの像を導く。全物理ANや外部計算の逆を
信用する命題ではない。Strict 2.670秒 / 3,110,748 KiB、
独立 2.967秒 / 2,692,160 KiB。全実pivot証明書は今回未供給。
