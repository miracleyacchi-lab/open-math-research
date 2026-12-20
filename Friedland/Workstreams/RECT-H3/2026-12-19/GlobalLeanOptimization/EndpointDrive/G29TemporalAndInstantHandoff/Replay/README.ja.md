# Temporal pak: データの再生
Python 3 + NumPy、固定の広域元レシピを使用する。

    python generate_small.py <g29_25_47_75_all.json> <output-directory>
    python verify_bank_split.py <output-directory>/g29_small_*_krylov.json
    python generate.py <small-pair JSON> <0 or 1 bank> <batch-length> <output-batch.json> [start-offset]
    python emit_pilot.py <output-batch.json> G29TemporalPilot01L.lean
    python emit_compact.py <output-batch.json> G29TemporalCompact01L.lean

8時点の実測用コマンドでは bank=0 と長さ8、pair=(0,1)、start-offset=0を使った。残差ごとの行列は元レシピの整数射影、各銀行の先頭1103列、単項剥離順を再生したもの。rank証明として扱う時は、疎成分と省略された零の両方の実行列照合、初期状態・全境界状態・観測・桁上限・全モーメントの検査に加え、Krylov–Bézout・剥離・共有2×2・所有腕をLeanで接続する。

このレポートは証明書生成・実測の研究用であり、公式提出ファイルではない。追加外部ファイルを参照する提出は行わない。
