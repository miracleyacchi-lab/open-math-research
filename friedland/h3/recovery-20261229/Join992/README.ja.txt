長方形 H3　旧版の証明と三入力の同値を接続する記録

結論

旧版の最終定理に対応する整数格子の命題を H3Exact とする。これは
4 ≤ a ≤ b < c < (a−1)(b−1) の全てについて、R=⌈abc/(a+b+c−2)⌉ で
接空間の和が全空間になる格子点の存在をいう。新しい同値定理の型は次のとおり。

RectangularH3.Unified269.exact992
  RectangularH3.H3Exact ↔ RectangularH3.Reduction980.lastThree
RectangularH3.Unified269.official992
  RectangularH3.Upper.Ridge.Verified950.H3 ↔ RectangularH3.Reduction980.lastThree

旧版の exactRoot を前提として残していない。U4 と FC は
RectangularH3.Upper.Ridge.fourth949 と RectangularH3.Unified269.fullFC
によって消去される。公式 H3 を得るには lastThree の証明が必要である。
H3_Reduction993.zip の logic/Scope990.lean の定義を用いる。

U2  RootPortSecond198 (fun a b c => thin (Charge101.unmet Unified93.second) a b c ∧ shortSecond a b c)
FA  Box193 (beyond Unified109.finiteA)
FB  Box193 (beyond (Charge101.unmetBox Unified93.fb))

この三つを一つにした値 t が得られれば Unified269.exact992.mpr t を使える。
現時点では三つの全域に対する t は未構築であり、H3 本体の証明としては扱えない。

検査方法

Join992.lean は通常の Lean ソースを二重に import したときに同名宣言が
衝突する問題を避けるために使った再構築プログラムである。Lean 4.33.1
の固定環境で Root269 と heads992.txt の243モジュールを先に読み込む。
この基底の依存込みの個数は14,759。旧版 exactRoot の存在を検査し、
fourth949 と fullFC がこの時点でまだ存在しないことを確認する。
extract992.txt の258モジュールから候補を集め、必要な宣言を依存順に辿る。
同名の既存宣言は旧版を優先し、新しい証明を旧版のもとで検査し直す。
追加の宣言には Environment.addDeclCore の doCheck を有効にした。
検査記録に verified が4,476行ある。これに加え、型と証明項を明示した
official983、noPremise983、exact992、official992 の4件を
Kernel.check、Kernel.isDefEq と宣言の追加で検査している。
official983 と noPremise983 は three979 を使った縮約前の三入力との同値である。
個数は宣言の検査回数であり、解いた形式数や独立の数学的補題の個数には換算できない。

復元に使うファイル

本アーカイブは旧版との接続を保存する差分である。環境全体は含まない。
PREV   H3_U4_Recovery951.zip の展開先
CACHE  H3_U4_Objects950.tar.zst の展開先。objects ディレクトリを含む。
FC     H3_FC_Root979.zip の展開先
SCOPE  H3_Reduction993.zip の展開先
SRC    PREV/FILES.tsv に書かれた11本のアーカイブを置いたディレクトリ
ENV    PREV の full で展開した固定環境。quick だけでは旧 Root269 の依存が不足する。
WORK   新規に作成される作業先。実行ごとに未使用の別の場所を指定する。

Linux 上で各変数を絶対パスに設定し、このアーカイブの展開先で実行する。
既に full 環境があるときは restore-base.sh の行を飛ばす。

sha256sum -c --quiet SHA256SUMS
bash "$PREV/restore-base.sh" "$SRC" "$ENV" full
bash replay-parent.sh "$ENV" "$CACHE" "$PREV" "$FC" "$WORK" "$SCOPE" saved

saved は検査済みの依存を使い、Join992.lean を実行してから leanchecker で再検査する。
末尾を object に変えると同梱した Joined992.olean.zst を展開・照合し、
leanchecker で Joined992 を再検査する。展開後のハッシュは Joined992.sha256 に記載。
rebuild では旧 Root269 と SCOPE の16モジュールをソースから再構築する。
旧版の全依存をソースからビルドし直す指定ではない。
旧版 Root269 自体の先行検査記録と今回の統合の記録は records/ で区別している。
old/registry.tsv は旧版の8,907モジュールと SHA-256 の対応表。
うち8,793本は ENV、86本は CACHE、1本は PREV、残る27本は old/ に入れた。
27本のうち Batch64 と Window63 はこの差分内ではオブジェクトのみとなる。
本記録は固定作業環境で行った検査を保存したもの。配布用にまとめた復元スクリプトは
構文と各ファイルの整合性を検査した。空の環境への全モードの再展開は未実施。

今回の検査記録と追加の U2 の範囲

records/join992.log の末尾で、official983 と official992 の使用公理を
collectAxioms で調べた。結果はいずれも propext、Classical.choice、
Quot.sound の三つだけだった。旧版と新規宣言の照合に使ったプログラムと
その出力をそれぞれ join/ と records/ に収録している。

U2 については統合済みの lastThree の右辺をさらに狭めた。
補足の u2/Direct996.lean は先行の Inputs993 を用いる独立のモジュールである。
Joined992.olean の中にこの追加分は入っていない。
同名の宣言を持つ二つの環境を同時に import しない。
trim996 の型は Reduction980.lastThree ↔ Reduction980.left996。
その左辺は exact992 で用いたものと同じ Scope990 由来の命題である。
今回 Lean が別々に検査した二つの同値から、数学的には H3Exact と left996 が同値となる。
この二つを一つにした新しい最終宣言は主張していない。

結果は u2/Proof.ja.md にまとめた。5≤a、25000≤b で d=E−L≤33 の範囲は
u2Through33 により RootPortSecond198 の型のまま閉じた。5≤a、25000≤b の下で
U2 の全ての条件を満たす場合には 34≤d、T=⌊(d+1)/2⌋、
b<max(25000,T(T−2+d)d) が必要。さらに d²≤E と 10d≤b の下で
2a≤d+2、d=2a−2 なら 2E≤a(a−2+d)d を得る。FA と FB は trim996 によって変わらない。
Rim994、Limits995、Direct996 の各ソースに strict の Lean 検査と別プロセスでの
leanchecker を実行した。u2/ 内の .PASS はソースとオブジェクトのハッシュである。
次のコマンドは統合版とは別の新しい作業先 WORK2 を用いて追加分を再構築する。

bash replay-u2.sh "$ENV" "$CACHE" "$PREV" "$FC" "$WORK2" "$SCOPE"
python3 u2/check-boundary.py

上の2行目は境界の別計算だけを実行する。復元に使用した先行アーカイブの
ハッシュは dependencies.sha256 で照合できる。さらに基底用の11本の一覧は PREV/FILES.tsv。

独立の再検査

統合版のモジュールに別プロセスで leanchecker -v Joined992 を実行し、
replaying Joined992 を確認した。終了コードは0。records/current.stats では
1行目が Join992.lean の実行、2行目がこの再検査で、順に入力名、コマンド、
終了コード、秒数、最大常駐量 KiB を記録した。records/Checked992.PASS は検査した
オブジェクトと再検査ログの SHA-256 である。python3 validate.py で、保存済みの
検査記録とハッシュ、U2 の境界計算を照合できる。Lean 自体の再実行には上記スクリプトを用いる。
