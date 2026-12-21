# 13:53 検証マップ
厳格/独立ログ、許容公理、公理監査、正確な宣言型は列挙先に保存。数値候補・条件付きのLean合格・公式切断は別。いずれも新たな無条件GridSpanではない。

| 証拠 | Strict / 独立K 秒 | Peak KiB | 場所 |
|---|---:|---:|---|
| D8 2型の貼り合わせ（2証人が必要） | 4.666 / 3.137 | 3,078,356 / 2,654,024 | D8Gale/Verified/D8GaleTwoSize1353.lean |
| D8 完全整数operatorの係数とmod左逆からの輸送 | 2.549 / 2.586 | 2,355,712 / 2,037,824 | D8Gale/Verified/D8GaleFiniteLift1353.lean |
| D8 完全operatorのmod単射仮定から複素GaleDirect | 2.040 / 2.490 | 2,348,004 / 2,037,252 | D8Gale/Verified/D8GaleFiniteInjective1353.lean |
| D8 保存LQの全2,401成分、9モジュール | 35.730 / 38.666 | 3,043,388 / 2,735,432 | D8LQ/ACCEPTANCE.tsv, log/ と D8LQComplete1353.lean |
| D8 実W0行5全56係数→同じ保存Q/AF | 2.779 / 3.075 | 3,186,920 / 2,750,544 | D8LQ/D8W0Row5Actual1353.lean |
| BAND 実ピボット先頭全行の結合 | 3.381 / 3.555 | 3,121,280 / 2,697,460 | BAND/Verified, BAND/Replay |
| BAND 初期実スライス両行68係数 | 10.285 / 5.146 | 3,414,528 / 2,976,732 | BAND/Verified/Slice0PhysicalTail |
| BAND 初期実スライスAN行10の10係数 | 13.743 / 6.325 | 3,357,420 / 2,833,560 | BAND/Verified/Slice0PhysicalANRow10 |
| HIGHER 実保持セル環の同一点ガード | 2.350 / 3.318 | 2,419,068 / 2,102,252 | Higher/Verified/HigherRawRetainedChartGuard1353.lean |
| HIGHER 同じ環への元セル変数代入と共通rank参照 | 3.550 / 3.595 | 2,429,696 / 2,102,668 | Higher/Verified/HigherRawRetainedChartWitness1353.lean |
| G7 元の全行核と商代表 | 2.959 / 3.308 | 2,405,372 / 2,086,780 | G9/ThirdG7CenterKernel1353.lean |
| G7 元ラベルの補集合による実核チャート | 3.133 / 3.723 | 2,403,100 / 2,086,480 | G9/ThirdG7OriginalCenter1353.lean と原ログ |
| G7 自由持上げ、元pairing不変 | 各原ログ | 各原ログ | G9/ThirdG7CentreLift1353.lean と G9/ThirdG7CentrePairing1353.lean |

数値のみ：D8Gale/ の numerical/cert artifacts。元トレースSHA、同じ437の原標点と明示係数表、nested witness、原pair/57 marked kernelの行列式・左逆数値が再現できる。代表2つのmod単射のLean証明は残る。新旧経路の推計には D8Gale/COMPARISON.json を参照。

分割アーカイブは `.part00`, `.part01`, … を番号順にバイト連結し、`ARCHIVE-SHA256SUMS` の外側ハッシュを検査。内部の受理証跡を照合し、既合格モジュールを再実行せず復元する。

最終固定D8入口：`RectangularH3.Case3aD8Gale.grid_13_38_375_of_two_mod_tests1353`、D8Gale/Verified/D8GaleRepresentatives1353.lean。唯一の未供給引数は `Function.Injective ((integralGaleTest e8 L8 x y).map (Int.castRingHom (ZMod 1009))).mulVec` と同じ `e2 L2` 版。Strict4.155秒/K4.179秒、3,206,108 / 2,774,520 KiB。元整数標点のパック入力 D8GaleRawData1353.lean は別モジュールでStrict0.923秒/K1.788秒（516,532 / 467,560 KiB）。

G29 807次：G29Physical/src/G29Small67PhysicalRow0Pilot1353.lean は固定実行列の第0行、src/G29Small67AXIRow0Pilot1353.lean はその同じ法1009行の8出力。23受理件・原公理監査・成功ハッシュと測定は G29Physical/log、SHA256SUMS、ACCEPTANCE.tsv。全幅βパックでも全detでもない。

G29最終808：G29/Final808 内に両接続の正確なLean型・原ログ・公理・object pin、G29/ACCEPTANCE-20261221T050941Z-22sealed.tsv と SNAPSHOT 同日付。窓全体Strict 127.631/K 106.292秒、wait 5.631/hold 235.718秒。
