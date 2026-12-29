長方形 H3　U2・FA・FB の範囲縮約　2026年12月29日
Lean 4.33.1　固定 Mathlib 環境

結論と検査範囲

H3 全域は未閉鎖。旧版では U2・U4・FA・FB・FC が五入力であり、
先行成果で U4 と FC を閉じた。今回の縮約後の正確な三入力は
RectangularH3.Reduction980.lastThree。宣言は logic/Scope990.lean、
定義を展開するための照会は Inspect993.lean と records/Inspect993.log にある。

H3Exact は、任意の 4≤a≤b<c<(a−1)(b−1) で
R=⌈abc/(a+b+c−2)⌉ としたときの整数格子上の GridSpan を求める。
本書では L=a+b−2、E=ab−R、d=E−L。目標値の同一性は旧版の定理型を保った。
三入力の一つを他の入力に数え替える操作や、未証明の幾何を公理として追加する操作はしていない。

主な宣言

・fiveGrid と highGrid は 5 点の構成を使う。ファイルは Grid981.lean、
  名前空間は RectangularH3.Reduction980。以下も同じ名前空間を基本とする。
・Root988.lean の uniform は j≥5、j+8≤a、3j²+5j≤2b、
  L≤(j−2)(E−L)、E<3b を満たす全ての Strict 形式で GridSpan を与える。
  sixth では 13≤a、50≤b、4L≤3E、E<3b が十分。
・同ファイルの allIntervals、boundedFB、RectangularH3.Upper.Ridge.FC.halfGrid は区間を
  元の格子証明まで接続する。FB では第三辺の上端について、3b<E かつ
  1000E≤ab·rate(a,b) のとき、2L≤E は不要である。
・Bound989 と Ceiling991 の数値補題を shortSecond_of_raw で
  元の U2 の条件から取り出した。ProofNotes.ja.md 第5、7、8節に証明を示す。
・Inputs993.lean の u2WideClosed と u2UniformClosed は該当部分の
  RootPortSecond198、faClosedPart と fbClosedPart は該当部分の Box193。
  全体の真偽が同値になる証明は reduce990。exact990 は旧版の同値定理を引数に取る。
  これらの宣言に対応する受理ログと使用公理を records/ に置いた。

厳密検査と整数集計

logic/ の16本はそれぞれ警告エラー、debug.skipKernelTC=false でコンパイルし、
別プロセスの leanchecker -v でも再検査した。各 .PASS はソースと .olean の
SHA-256。対応する bin/ と logic/ のファイルを同じディレクトリに置けば
sha256sum -c で照合できる。各 .stats はコマンド、終了コード、秒数、最大常駐量 KiB。
公理確認に用いた標準の三公理は propext、Classical.choice、Quot.sound である。
旧版 Root269 の .log、.stats と .PASS は先行版の記録をそのまま再収録した。

3,042組、24,032区間と 2,059,884 個の整数添字は証明書の規模である。
自動生成した区間データを Lean の決定手続きで検査し、証明書のカバレッジを
全称定理 Certificate987.uniform にした。元の未証明数をこの数で割ることはできない。
第6節の上端については、ランクを走査する計算と第三辺を走査する計算を併用した。
未照合の非該当条件があるので、最後の列も実際の未証明数の断定には使えない。

復元

A. H3_U4_Recovery951.zip の restore-base.sh と FILES.tsv で Lean と Mathlib の
   固定環境 ENV を用意する。この保存分は quick でよい。
   CACHE は H3_U4_Objects950.tar.zst を展開して objects ディレクトリを含む場所。
   PREV、FC はそれぞれ H3_U4_Recovery951.zip、H3_FC_Root979.zip の展開先。
   NEW ごとに別の、まだ存在しない作業先を使う。
B. この保存分のディレクトリで sha256sum -c SHA256SUMS を行う。
   bash replay-scope.sh ENV CACHE PREV FC NEW1 で16本を再構築する。
   bash arithmetic.sh ENV FC NEW2 で区間の生成・証明と評価器の別集計を再計算できる。
   bash verify-counts.sh は C++17 と Python 3 で上端の比較を再現する。
C. python3 validate.py で同梱16本のソース、出力、検査記録の整合性を確認できる。
   tests/ は統合手順の部分検査用。旧版の exactRoot を読み込む前の検査を
   それぞれ別の環境で行った。records/tryu4.log では U4 側2,129宣言、
   records/tryagain992.log では FC と縮約側856宣言を再検査した。
   各補助検査は全16本の個別検査とは別のもの。この保存分の最終定理は
   three979 ↔ lastThree および (H3Exact ↔ residual) → (H3Exact ↔ lastThree)。
   元の exactRoot を同一環境で適用したという意味ではない。

参照元

・H3_U4_Recovery951/papers/V24.tex の第6.119、6.147、7.25、8.112節および式(48)〜(50)。
・同 ZIP の old/Root269.lean と oldlink/Root951.lean、H3_FC_Root979/source/ の
  Root979.lean、FC954.lean 等。旧版の検査用ソースは tests/Root269.lean にも収録した。
・GitHub の作業先は miracleyacchi-lab/open-math-research の
  research/h3-recovery-20261229。メインと並行作業ブランチは変更していない。

