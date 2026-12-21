# BAND pilot：片方向の実窓入力
旧pilotの固定実行列・固定窓を使用。D8の行列・対核と同一視しない。

* RectangularH3.LowDeficit.BAND.pilot_actual_pair_slices_of_normalized1248：実 pilotPairMatrix の左正規化と既合格N_free=Iを消費し、任意の元実接行列の余法線uの95スライスをpairPilotNで復元する。Strict 2.440s/3,110,336 KiB、独立3.281s/2,694,396 KiB、許容3公理。実左積全体は未供給。
* RectangularH3.LowDeficit.BAND.win0_to_win1_of_actual_normalized_1248：win0L×win0Physical win0Kが[I|-N_top]となること、元余法線と5実スライスの仮定から、6自由座標の唯一のcarryと次窓の実零化へ。旧consumerのhAと逆包含は仮定にない。Strict 2.780s/3,134,324 KiB、独立3.403s/2,716,452 KiB、許容3公理。条件付きであり、無条件carry/GridSpanではない。
* pair_actual_reconstruction_iff1015は、全pilotPairMatrix核上の順方向復元が、AN=0と135次実ピボット単射性の同時成立と同値であると証明済み。従って「片方向」の名称だけでは数学的義務を減らせない。片方向を真の余法線のみに使う、または同一の正規化積証明を消費して重複検査を避ける場合に限って削減余地がある。

## 証明の照合量と失敗箇所
* 対行列の正規化積の出力は22,815。旧の135²ピボット積＋135×34 ANも22,815。受理済みAN 5成分そのまま、残4,585。新しいAN各成分の計算は投入していない。全逆行列を作らない。
* 窓0の正規化出力720、保存Lは24²すべて非零ゆえ直接17,280積。受理済み330物理A係数を使って差分だけでも13×24×30 = 9,360項。一方、元の物理A= C×Wを390の未照合出力（行9、12–23）について確認する余地がある。単に密なL×Aへ置き換えない。実Cの局所リテラルと局所CWを分離し、同じ実入力を正規化にも使う。
* 行9の物理CW列0の直接baselineでStrict interpreterメモリ例外、4.162s/3,431,940 KiB、独立未実施。これは全窓の成功実測ではない。C9の全34出力を一度に物理テープへ還元した別試験はStrict kernelメモリ例外、7.612s/3,432,288 KiB、独立未実施。これらの巨大展開は再走しない。
* 新規の無条件GridSpan・公式除外なし。BANDはpilotから真の窓入力、全連鎖と終端零化、標数0輸送の順。旧端点の全件は再検査しない。
* 物理C9の全34係数を、8+8+8+8+2の局所読戻しとjoinで受理。完全な型は RectangularH3.LowDeficit.BAND.win0_C9_actual_tape1248 (j : Fin 34) : win0CRead 9 j = win0C9Tape1248 j。全5片+joinのStrict合計21.075s、独立合計23.974s、ピーク3,236,052/2,809,340 KiB、許容3公理。proof checker の元行列読戻しが成立したので、Pythonリテラルだけの証拠ではない。
* 確定C9を消費する物理CW行9全30列baseline：Strict 20.125sでタイムアウト、3,136,484 KiB、独立未実施。4新規C片＋join＋このbaselineをまとめたguardは待2.954s、保持57.009s。別のCW先頭10列はStrict kernelメモリ例外、10.986s/3,431,892 KiB、独立未実施。CWの長いdot展開は再走せず、次はWも局所語として読戻し、整理済みCと実W係数の積だけをpacked/分割検査する。
* 残存数：C9の34成分が解決したが、物理hAの新規受理はないため残390/720、hPair ANは残4,585/4,590。実対左積の全体、実窓0左積、実5スライスと無条件carry、終端零化はいずれも未供給。
