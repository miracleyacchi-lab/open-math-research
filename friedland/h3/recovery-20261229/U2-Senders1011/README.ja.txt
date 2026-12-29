長方形 H3　U2 の新しい格子構成と第2入力の縮約

1　何が閉じ、何が残っているか

U2 の全域証明、FA、FB は未完了である。旧版で閉じた U4 と FC は引き続き不要である。
この差分では U2 を優先した。以下の二つは統合版 Joined1011 の定理である。

RectangularH3.Unified269.exact1011
  RectangularH3.H3Exact ↔ RectangularH3.Reduction980.left1011
RectangularH3.Unified269.official1011
  RectangularH3.Upper.Ridge.Verified950.H3 ↔ RectangularH3.Reduction980.left1011

left1011 は logic/Port1010.lean の末尾にある。内訳は以下の三つである。

U2  RectangularH3.Reduction980.leftSecond
FA  Box193 (beyond Unified109.finiteA)
FB  Box193 (beyond (Charge101.unmetBox Unified93.fb))

originalSecond は RootPortSecond198 (Charge101.unmet Unified93.second)。
second1011 は originalSecond と leftSecond の同値を独立に与える。
leftSecond は元の領域を thin、shortSecond、tighter996、sharp1002、
sharp1010、broad1010 の全てで絞った命題である。RootPortSecond198 の元の
仮定はそのまま保つ。reference/Types993.log は前段の型確認で、旧版の
residual の表示を含む。この中の旧版の入力数を今回の残りと混同しない。

L=a+b−2、R=⌈abc/(L+c)⌉、E=ab−R、d=E−L、m=⌊E/d⌋、s=E mod d。
GridSpan は一つの整数格子配置で複素テンソルの全てを接空間の和で表す命題である。

・u2Through57 は元の U2 のうち a≥5、b≥25000、d≤57 を閉じた。
  前回の u2Through33 から d=34～57 の範囲が加わった。
・medium1011 は a≥5、b≥3500、d≤24、かつ 4a≤b または d≥16 の場合を扱う。
・roof1011 と outside1011 はそれぞれ broad1010 と sharp1010 が不成立の部分を扱う。
・Grid1001 の movingGrid1001 と Moves1008 の movingGrid1005、privateGrid1008 は、
  数値仮定を明記した全称的な格子定理である。有限表の検査には依存しない。
・twoExamples1011 と case54_25817、case54_25837、case54_25841 によって、
  形式 (a,b,c;R) の次の5件について個別の GridSpan を証明した。
  (16,26045,390118;390627)　(17,28254,451472;452015)
  (8,25817,180282;180659)　(8,25837,180422;180799)　(8,25841,180450;180827)

上記の証明の概要は Proof.ja.md にある。Incidence.ja.md は別の紙面での拡張である。
a≥5、b≥100、4a≤b、7d≤b、2≤d、s<m の場合を扱う。第24版の定理6.61と
系6.64との差も記した。新しい4モジュール Incidence1012、Blocks1013、
Cost1014、Numbers1015 が検査したのは整数条件、次元比較、行数配分、
4例の数値等である。これらを使った紙面の幾何学的証明の Lean 化は未完了で、
統合定理でこの主張を使っていない。census.py の open は最初の二構成だけに関する
記録である。元の非該当条件の全てを検査したという意味も、反例という意味もない。

2　検査したもの

order.txt の先頭15モジュールと補足の4モジュールは Lean 4.33.1 の固定環境で
警告をエラーとし、カーネル検査を有効にして作成した。各モジュールには別プロセスで
leanchecker -v を実行した。records/ の各 .stats は、入力、コマンド、終了コード、
秒数、最大常駐量 KiB の順に記録した。検査済みソースとオブジェクトは各 .PASS で対応する。

旧版と軽量側で同名宣言を二重に import しないため、logic/Join1011.lean は
Joined992 と新しい格子構成を先に読み込む。Direct996、Reduce1002、Tight1010、
Port1010 の必要宣言を追跡し、既存宣言を優先して doCheck を有効にして追加する。
基底は依存込み14774モジュールで、ログには verified が201行、KERNEL OK が15行ある。
これらは宣言の件数であり、証明したテンソル形式の件数ではない。
Pay1001、Pay1005、Pay1008 にそれぞれ実証明を渡し、最終的な宣言を Kernel.check、
Kernel.isDefEq と宣言の追加で検査する。これらの Pay は独立の前提として残らない。
bundle1011 は公式との同値、U2 の各範囲、例の検査をまとめた連言である。
records/join1011.log にその推移的な使用公理を、records/Joined1011.kernel に
別プロセスの再検査を記録した。公理は propext、Classical.choice、Quot.sound。
Lean 側の import は Joined1011 のみでよく、Port1010 と併用しない。

3　参照箇所と再現
GitHub で zip.part000 などに分かれている場合のみ、同じ接頭辞の断片を番号順に
バイナリ連結して最初に元の ZIP を作る。配布の ZIP はそのまま使用できる。
cat H3_U2_Senders1011.zip.part[0-9][0-9][0-9] > H3_U2_Senders1011.zip

reference/ に第24版の第6.112～6.119節を原文のまま抜粋し、Edge41、WaveRoot42、
Rim42、Mix43、Chart47、Precut47、FirstRow47、PolyRoot47、Many48、Bank48、
Cut49、Border49、Root49 の先行ソースを添えた。texts.sha256 は照合した原資料のもの。
Root49.tsv は Root49 を含む旧プロジェクト依存6212件と旧台帳の SHA-256 の対応。
6153件は同じ実ファイルで、場所が異なる59件はハッシュを照合した。
利用した親の研究ブランチ上のコミット
https://github.com/miracleyacchi-lab/open-math-research/commit/86413cb6ac10e8a69d0a9f672b93e4a3bffe43c6

この差分には新しいソース、検査記録、対応する .olean を収録した。旧環境は含まない。
まずこの展開先で次の2行を実行すると保存データの整合性を確認できる。

sha256sum -c --quiet SHA256SUMS
python3 audit.py

監査には Python 3 と zstd が必要。これは Lean の再実行とは別の検査である。
再実行には dependencies.sha256 にある先行ファイルを使う。Linux で次の変数に
絶対パスを指定する。環境構築は ARCH/README.ja.txt も参照する。

PREV    H3_U4_Recovery951.zip の展開先
CACHE   H3_U4_Objects950.tar.zst の展開先。objects を含む。
FC      H3_FC_Root979.zip の展開先
SCOPE   H3_Reduction993.zip の展開先
ARCH    H3_Join992_U2_996.zip の展開先
SRC     PREV/FILES.tsv に指定した11本のアーカイブがある場所
ENV     PREV の full 環境。既存なら最初のコマンドを飛ばす。
OLD、LIGHT、WORK はそれぞれ存在しない異なる作業先を指定する。

bash "$PREV/restore-base.sh" "$SRC" "$ENV" full
bash "$ARCH/replay-parent.sh" "$ENV" "$CACHE" "$PREV" "$FC" "$OLD" "$SCOPE" object
bash "$ARCH/replay-u2.sh" "$ENV" "$CACHE" "$PREV" "$FC" "$LIGHT" "$SCOPE"
bash replay.sh "$ENV" "$CACHE" "$PREV" "$SCOPE" "$ARCH" "$OLD" "$LIGHT" "$WORK" rebuild

親は object モードにして保存した Joined992 のハッシュに固定する。
最終行の rebuild は新しい19モジュールと統合処理を実行し、再検査する。
最終行のみ object に変更すれば同梱の20個の .olean を展開し、再検査する。
どちらも旧版全体をソースから再構築する操作ではない。検査実績は作業環境でのもの。
配布向けに整理した復元スクリプトは構文とデータを照合した。空環境からの通し実行は未実施。

4　追加の個別検査

Marks.ja.md に4件の実配置に対する有限体での検査を記載した。うち3件は s≥m。
これらも元の U2 の全ての非該当条件を満たすと主張するものではない。
C++17 で実行できる。実行後に保存したログの全バイトと照合する。

bash test-marks.sh
