# 数値証明書の局所検証

- `G29UKernel1_768_1103`: 右側 (Uq) の数値行768〜1102、計335行。128以下の3区間。行列 (U) とベクトル (q) の実バンクへの同一性と左側全行・右側残りは別。
- `G29PackedTile1_900_1000_2_64`: 右側 (LU) の数値タイル、開始行900・開始列1000、2行×64列。汎用の `zmod_matrix_tile_of_exact_pack` は多行・多列の桁を1本の整数式から復元する。校正用タイルは数字の計算を独立検証し、まだ全PLUの実行列照合ではない。
- 生成コード: `python gen_uq.py <G29-BLOCK evidence> <block01-side-q.json> 1 768 1103` と `python gen_packed_tile.py <G29-BLOCK evidence> <block01-side-q.json> 1 900 1000 2 64`。ソース全体のハッシュはログ。実チェックでは `OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1`。
- 添字の読み替え `transpose_bank_kernel_of_flat01` は一般型で検証し、具体的な大行列の展開を避ける。
