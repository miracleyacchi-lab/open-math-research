# D8 継続差分

Continuation-1159 の受理済み20件は再検証しない。凍結済みオブジェクトとログのSHA256一致のみを確認する。新しい差分を同じ stage object ディレクトリに重ね、基準の Lean 4.33.1、-j1 -M3350、warningAsError、独立 leanchecker -v、共有 flock と既定メモリ可用性ガードを維持する。

終端の新しい数値 readback は元の seed1/lag0 の trace を固定SHAで照合し、window60 の 52×3 基底全体と slice373/374 の 57×8 基底だけを抽出する。空のダミーバンクは終端入力で参照されない部分の補助であり、以前の窓の核証明を代替しない。terminalTail は実行列変数の Sum.inr と slice 索引から、元の 44–51 行を選ぶ。終端の零化に成功した場合でも、元の pair・fresh slice の物理核同定と残り窓の連鎖、GridSpan、公式 cut は別の証明義務。

ファイル gen_tail1226.py と .template は元の trace と terminal-factors.json を入力として terminal readback のソースを再生成する。Leanソースと既合格 .olean/strict/kernel の対応は Verified 内の *.accepted を使う。
