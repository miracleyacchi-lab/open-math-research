長方形 H3　5点の格子証明と U2 の数値境界　2026年12月29日

この保存分で確認した三つの結果

1. RectangularH3.Reduction980.fiveGrid は Strict a b c と
   12≤a, 44≤b, 3L≤2E, E<3b から GridSpan a b c (expected a b c) を与える。
   highGrid は 16≤a, 44≤b, 3L≤2E, E≤3L に対応する。
   Strict は 4≤a≤b<c<(a−1)(b−1)、L=a+b−2、E=ab−⌈abc/(L+c)⌉。
   この二定理には H3Exact や旧版の同値定理を仮定していない。

2. SmallDiff989.narrow と bounded は U2 の既存の除外条件を数値化した
   仮定からの補題。ProofNotes.ja.md 第5節に各仮定の由来を記した。
   5≤a、2≤d=E−L≤31 のとき b<25000 へ制限できる。
   このファイルの Lean 証明は数値仮定を引数に取る。元の U2 命題から
   自動的に全仮定を取り出す箇所はこの保存分には含めていない。

3. Certificate987.uniform は A・B の全3,042組に対する24,032区間を
   検査している。以前保存した H3_Intervals987.zip と同じ8本を同梱した。
   結論は bill と feas または fan を満たす整数区間の存在である。

検査の意味

logic/ の全12本を Lean 4.33.1 の警告エラー、カーネル検査有効でコンパイルし、
別プロセスの leanchecker -v でも再検査した。bin/ はその出力。records/ の
各 .PASS はソースと出力の SHA-256、.log は公理表示、.kernel は独立再検査、
.stats は終了値、秒数、最大常駐量 KiB を含む。標準の propext、Classical.choice、
Quot.sound 以外の追加公理を主要定理に使っていない。

ProofNotes.ja.md のうち第2節の j≥5 は Scalar982 にある数値部分までが受理済み。
第3節の FB 低域、区間の結論から元の GridSpan への接続、三入力をまとめた同値は
この保存分の検査対象外。第6節は整数の上端を重複なく数えた独立計算である。
FA と FB の非該当条件を全て適用した未証明数は表からは得られない。
U2、FA、FB の無条件証明および H3 全域の閉鎖を主張しない。

再検査

先に sha256sum -c SHA256SUMS をこのディレクトリで実行する。
以前保存した H3_U4_Recovery951.zip の restore-base.sh の quick 環境を ENV、
H3_U4_Objects950.tar.zst を展開して objects を含む場所を CACHE、
H3_U4_Recovery951.zip と H3_FC_Root979.zip の展開先をそれぞれ PREV、FC とする。
bash replay-scope.sh ENV CACHE PREV FC NEW で新規 NEW に全12本を再構築する。
bash arithmetic.sh ENV FC NEW2 で整数区間と評価器の別計算を再現できる。
bash verify-counts.sh で第6節の上端比較を再現できる。最後の検査は C++17 と
Python 3 だけを用いる。アーカイブの展開先を入力、存在しない別のパスを出力とする。
依存元の証明は旧 Root269 と同名の宣言を含む復旧版であるため、旧 Root269 と
復旧用 Remainder269 を同時に import しない。

参照箇所は H3_U4_Recovery951/papers/V24.tex の第6.119、6.147、7.25、8.112節、
同版 old/Root269.lean、H3_FC_Root979/source/Root979.lean と FC954.lean。
GitHub の研究ブランチは research/h3-recovery-20261229。
