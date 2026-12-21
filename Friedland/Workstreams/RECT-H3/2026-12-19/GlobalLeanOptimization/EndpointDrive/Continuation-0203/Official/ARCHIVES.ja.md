# G29 再開資料

- Archives/G29-all25-objects-0203.tar.gz は Cyclic 作業場所を基準に展開。
  新規の全受信先・GridSpan までの .olean のみ。
- Archives/G29-all25-receipts-0203.tar.gz は Cyclic 作業場所を基準に展開。
  25受信先の対応表、今回の新証明ソース、厳格/独立の元ログ、公理、
  薄い公式ルートの import pin を含む。
- Archives/G29-official-object-0203.tar.gz は Continuation-0203 を基準に展開。
  G29切断を消費する最後の公式 .olean のみ。
- Archives/G29-g0-0203.tar.gz は Continuation-0203 を基準に展開。
  別レーンの具体的な g=0 先行証拠と対になる元ログ。
- 大きな束は .part00,.part01,... の順で結合し、
  ARCHIVE-SHA256SUMS の元ファイル名とハッシュを照合。
  旧受理オブジェクトは凍結した0134以前の固定ハッシュで取得。

旧テープは再実行しない。各受理ファイルの4点ハッシュは
Cyclic/ACCEPTED-SHA256SUMS または同梱各 log/*.accepted を使用。
後の根には旧P35と無条件G29の実消費を含む新公式同値を使う。

この公開パスでは Cyclic/RESUME.ja.md のローカル Verified/ 以下を
上記三つの G29-all25-objects／G29-all25-receipts／G29-official-object
へ分割して掲載する。公式追加後の各オブジェクトの値は
Cyclic/ACCEPTED-SHA256SUMS と同じで、tar自体のSHAは公開manifestに従う。
