# U2・FA・FB の検証結果　2027年1月2日

## 今回の結論

U2 の研究表56,018組のうち、明示した5,779組の GridSpan を Lean で証明しました。FA と FB は a∣2r または b∣2r の全域が閉じました。claudeU2Closed、FA・FB 全体の無条件証明は未完成です。既存の公式 PR #434963 は4分割と H1 の証明です。今回の変更は研究ブランチに保存しました。

集約入口は fabproof/U2MultiResult.lean と fabproof/OfficialReduced.lean です。前段の RESULT4008.ja.md は当時の記録です。そこに挙げた FA の二候補は今回証明しました。個別の113組には (5,15,27) の新しい計算証明が入っています。

## 有限計算

R=⌈abc/(a+b+c−2)⌉ とします。元の有限表は base/allbounds/complete.csv、証明した各組は cases5779.csv です。multi_plane は一般の構成により証明できる行、individual は個別の Lean モジュール、in_4008 は前段の明示一覧への所属を表します。

| 対象 | 件数 | Lean の証明 |
| --- | ---: | --- |
| 元の研究表 | 56,018 | RankTable.exact_count |
| 複数の受け手を使う構成 | 5,690 | MultiJoint.finite_block |
| 個別計算 | 113 | Advance113.all_certified |
| 個別計算のうち上の5,690組に含まれないもの | 89 | MultiFinite113.extra |
| 重複24組を一度だけ数えた合計 | 5,779 | MultiFinite113.count と proved |
| 明示一覧の補集合 | 50,239 | MultiFinite113.exact_count |

各小表の所属、判定、整列、個数を MultiPiece と MultiBatch0～3 で検査し、上下端の不等式から表の間での重複を排除して MultiTableFast で合成しました。計算は decide +kernel によります。Python の照合は独立した再計算で、Lean の前提にはしていません。

50,239 は未証明数ではありません。MultiFinite113.finite_iff は、補集合に Narrow.Left と MultiPlane.check=false の両条件を加えた正確な同値です。等価な別表現の MultiFinite113.endpoint では、個別113組の除外に同じ二条件を加えました。この後者の残余について、体積 abc の最小値2100と、具体例 (5,14,30) を min_volume と first で証明しました。MultiBand.below は元の表の abc<2100 を全て証明します。残余への所属は反例を意味しません。

## 第24稿の幾何と無限側

- §6.161 の構成を拡張し、旧版の q≤1 を取り除きました。q は先に割り当てる平面の数です。MultiCorrection は同じ座標を用いる補正を全受け手に拡張します。MultiVirtual は各受け手の各基底列について、他の受け手の商空間の成分が消えるように連立方程式を解きます。MultiRaw は巡回配置と、行き先から元の平面へ戻る添字を証明します。MultiGlobal はこれらを共通の座標で合成します。
- MultiPlane.sound が使う十分条件は、軸を適宜交換し、a=2s、B を他方の軸、R=sm、K=2B−m−2 としたとき、B<m、m+2<2B、⌊(m−B)/K⌋+3≤s です。
- MultiCenter.central は Boundary.Core の全域で、一方の軸が偶数かつその軸が 2R を割り切る場合を解決します。HalfFamily.old_upper は全ての自然数 n≥300 について、旧 Upper の例 (8,70n+49,126n+99) を階数 360n+252 で証明します。
- work/U2Lemma810.lean の補題8.10の形式化は d+1<K、K+3≤p、3q+1≤p−l、2(p+e+q)≤5l の仮定を持ちます。第24稿の全適用範囲と、共通の射影データに関する一般の同時実現は今回の半整除構成だけでは得られていません。

## FA と FB

HalfBox.Half a b r を a∣2r ∨ b∣2r とします。元の Box193 が課す literalFiniteWindow0031 と Q193 からは a∤r、b∤r と ab−r>3b が得られます。Half の成立する軸は偶数です。軸交換後も E=ab−r は 3B と 6s の両方より大きく、E=s(K+2) と s≥3 より 3(K+2)≤E です。これらから m−B<(s−2)K が出て、上の十分条件が成立します。

- MultiEvery.lean の every_half は Box193 Half を証明し、remove_half は任意の範囲 S に対して Half の除外を許します。
- MultiPhysical.lean の first と second は GridSpan 16 17 119 216 と GridSpan 16 18 132 232 の直接証明です。
- MultiFAB.lean の remaining は元の finite1275 と Box193 (other A) ∧ Box193 (other B) の同値です。両方の非整除部分は残っています。refine_boxes は既存の二範囲への同値を与えた場合にも使えます。CP2215 全体を再インポートしたという主張はしません。

## 公式提出との対応

- [既存の公式 PR #434963](https://github.com/lefttosolve2/open-math-agents/pull/434963) の分割ソースと同じファイルを読み込みました。SHA-256 は d824df02fab10e817171d6df7952beb54b84ab237ef3c056293b6634a0784081 です。
- OfficialParts.lean の first は公式 H1 を再証明しました。finite_exact は公式 H2 と研究側 Endpoint.H2 の定義上の同一性です。part3、part4 は公式 H3・H4 について既存構成と今回の判定を除外しても同値であることを示します。
- OfficialReduced.lean の explicit_table は公式 H2 を明示表の残余に接続します。remaining_three は残る3枝の同値です。reduce は residual2、residual3、residual4 を入力とする条件付き定理です。既存の公式 PR に今回の変更は含まれません。

## 検証・復元

1. 累積 ZIP を別の作業ディレクトリに展開し、bash verify5779.sh hash を実行すると旧台帳から順に監査します。Lean 4.33.1 の同じ環境がある場合は bash verify5779.sh replay で集約2モジュール、all でこの版の追加30モジュールを再検査します。old は旧134個を再検査します。rebuild は作業コピーで追加分を再コンパイルします。
2. 別配布のランタイムが必要な場合は hashes の3ファイルを data/ に置き、bash verify5779.sh restore を実行します。復元手順と旧基底の由来は RESULT4008.ja.md にあります。旧134個は SHA-256 の照合と leanchecker での個別検査が完了しています。oldK.log に記録しました。21個はこの復元セットに元のソースがなく、保存済みオブジェクトを使いました。旧有限核は、選択した宣言の型と値を検査してから組み込んでいます。
3. GitHub 版 Source5779.zip は Source4008.zip に重ねる追加ソース・検証ログです。コンパイル済みオブジェクトは累積 ZIP にあります。これらのファイルは研究用です。公式の単独提出ファイルではありません。
4. 検証入口の公理一覧は U2MultiResult.log で28件、OfficialParts.log と OfficialReduced.log で計8件です。全て propext、Classical.choice、Quot.sound の範囲内でした。これは各定理が宣言した仮定の下での検査です。

[前段の保存点](https://github.com/miracleyacchi-lab/open-math-research/commit/b53d2440932c5cad01b791442bbe304cc3174170) と [複数平面の証明・旧134件の検証](https://github.com/miracleyacchi-lab/open-math-research/commit/ad7d2b9e61a6651d0db9fb1fe8b9804cbca83f1e) を参照できます。第24稿の原文は base/reference/Friedland-V24.tex にあります。
