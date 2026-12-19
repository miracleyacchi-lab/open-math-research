# CENTERED a=32の再生に並行した局所検証

- G29: 固定座標の種から短い前進計算へ移す等式を独立検証。候補核ベクトルのリスト上の共有評価4値 (407,188,603,9) も独立検証。旧ランダムアクセス版は130秒でtimeout、新しい逐次zip版は厳格2.997秒、独立2.634秒。逐次版を実列に完全に接続する表照合、両側PLU、hredは残る。各証拠のscopeを混同しない。
- OUTER: `collision_actual_selected_onto` により、同じ実データを与える型の下で選択ブロックの補正行 `(D-u*A1)*ownerKernelFrame A0` に非零左関係がなく、ker A0上から全射であると確認。全受信先の前提供給・ブロック補完・GridSpanは未完。
- EARLY Gap2: 公開固定版 d367950139538e540e52769a5f49dd9bf3ef0db7 の `2026-12-16/second-gap-and-donor-packing-limits/second_gap_residual.py`、seed=7、(11,17,28), R=97, ordinary base=873, 残差63×61。mod1009の厳密算術で先頭61行の行列式696。行列のSHA256-u16le `09a92bf782b67d1786dcbed5ec18ebbeb26128d063453c17db28470dbb5bf207`。Leanは固定先頭61行と逆行列のデータ、積の先頭1行のみ検証済み。残り60行と実接空間への接続は未完。gzipはデータファイルのみで、検証には展開して `Gap2JointData.lean` とする。旧データ記法の深いベクトル構築は配列に変更した。先頭行の素朴計算は厳格20.412秒・独立42.285秒、全体に同じ方式を拡張する前にpacked／逐次方式を比較する。
