# Continuation-1854: 保存・再開マップ
- `ACCEPTANCE.tsv`：今回の厳格Lean／独立leanchecker受理物、ソース・オブジェクトSHA-256、時間・ピークRSS、公理。未実施・失敗診断・外部数値は含めない。
- `REUSED.tsv`：直前のものとソース・オブジェクトが同じ再梱包。旧受理を再計算しない。
- `ARCHIVE-SHA256SUMS`：各作業の復元ハッシュ。GitHub上でバイナリがpart00等に分かれている場合は番号順に連結してチェックしてから展開。ログ本文は生ファイルとしても可能な限り保存。
- `Endpoints/Verified/`：新しい公式根、同じ宣言・本体を維持した小型の二つのimport差分。再開順・完全な依存ピン・選ばれたLEAN_PATHは `Endpoints/Replay/`。ここに保存した同名overlay二個は照合して先に読ませる。旧ソースや基準コミット上のオブジェクトは書き換えない。
- `Audit/PAPER-LEAN.ja.md`：論文第14/15版の節・定理・算術代入・必要なLean入力の比較。BANDのAppendix M.2外部数値は `Audit/BAND-paper-M2.json`。他配置への転用や、現在の接行列のformal証明と見なさない。
- `BAND/D8/D8Mixed/G29/G9`：各末尾のSTATUS、明示の未供給入力、および原ログから再開位置を決める。無条件の証明や公式切断は入力の証明が全て揃った型だけ。時間の比較では純計算、共有待機イベント、保持、失敗の診断を分ける。
