# Friedland 平方形式：継続検証と可変幅 core の拡張

2026年12月7日（JST）

**今回の対象にした証明の連鎖と計算は再検証できた。さらに、core の幅と二つの scalar 方向の割当を独立に選ぶ一般化により、以前の構成で残った無限族の制限を取り除けた。元の割当命題全体は未解決である。**

この記録は、すべての過去ファイル・全論文を検証したという主張ではない。紙上の数学的証明、有限体上の厳密計算、既存 Lean 検証の確認を区別する。

## 1. 正確な目標

割当先は次の元の親命題である。

    Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2

その原定義は、\(3\le a\le m\)、\(m<(a-1)(m-1)\)、指定された例外の除外、\(a\ne5,6\)、\((a,m)\ne(7,8)\) の下で

\[
r=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,\qquad D=2am^2+1
\]

とし、成分が \(\{0,\ldots,D-1\}\) に属する \(r\) 個の因子三つ組を求める。その因子における接写像

\[
(u,v,w)\longmapsto
\sum_{\ell=1}^{r}
\bigl(u_\ell\otimes y_\ell\otimes z_\ell
+x_\ell\otimes v_\ell\otimes z_\ell
+x_\ell\otimes y_\ell\otimes w_\ell\bigr)
\]

が \(\mathbb C^{a\times m\times m}\) に全射であることが要求される。

原定義のファイルを [sources/assigned_parent.lean](sources/assigned_parent.lean) に固定した。元の Git blob は bc73a94c5ea4f7cc354ad490763be63b21276e26。未受理の追加分割の子命題へ目標を置き換えていない。

## 2. 実行した検証

| 対象 | 結果 | 証拠 |
|---|---|---|
| 受領済み4 ZIP | 全件 CRC 正常。提供された manifest も照合 | [PROVENANCE.json](PROVENANCE.json) |
| 4 ZIP 内の16コマンド | 全件終了コード0、標準出力が以前の記録と完全一致 | [旧検証の再実行](audit/replay/summary.json) |
| 後続の generic-overmarked / multiple-owner の5コマンド | 全件終了コード0。generic verify は以前の分割ログを連結した内容に一致 | [後続検証の再実行](audit_dynamic_proof/replay_logs/summary.json)、[分割ログの照合](audit_dynamic_proof/replay_logs/generic_stitched_match.json) |
| 元のヤコビ行列の独立検算 | 13個の因子証明書すべてで全行階数 | [従来構成7件](audit/literal/results.json)、[新構成6件](audit/variable_validation/results.json) |
| 負の対照実験 | 1点の接空間、既知の \(3\times3\times3\) 欠損例を期待どおり判定 | [対照結果](audit/literal/negative_controls.json) |
| 任意 \(t\) の整数構成 | 10,000件の圧縮算術、37件の明示的割当、5件のブロック配置が一致 | [family_all_t.log](audit/family_all_t.log) |
| 不均衡割当の必要十分条件 | 1,500件の直接列挙と一致。628件では明示的配置も検査 | [unbalanced_quota.log](audit_divisibility/unbalanced_quota.log) |
| 共有 core の局所定理 | 1,024件の厳密局所検算が成立 | [局所結果](literature_core/shared_core_results.json) |

元のヤコビ行列は、縮約系を使わず、実際の全因子から三種類の列 \(yz,xz,xy\) を組み立てた。C++ の独立消去実装を使用し、浮動小数点の数値階数判定は行っていない。

| 形式 | 構成 | \(r\) | 元の行列 | 確認した素数 |
|---|---|---:|---|---|
| \(8\times9\times9\) | 従来 | 27 | \(648\times702\)、階数648 | 1009, 1013 |
| \(10\times12\times12\) | 新・\(h=4,k=5\) | 45 | \(1440\times1530\)、階数1440 | 1009, 1013 |
| \(12\times15\times15\) | 従来・\(h=4,k=2\) | 68 | \(2700\times2856\)、階数2700 | 1009, 1013 |
| \(12\times15\times15\) | 新・\(h=5,k=8\) | 68 | \(2700\times2856\)、階数2700 | 1009, 1013 |
| \(14\times15\times15\) | 従来 | 75 | \(3150\times3300\)、階数3150 | 1009, 1013 |
| \(16\times21\times21\) | 従来 | 126 | \(7056\times7308\)、階数7056 | 1009 |
| \(20\times20\times20\) | 新・\(h=8,k=18\) | 138 | \(8000\times8280\)、階数8000 | 1009, 1013 |

同じ形式の異なる構成を区別して13証明書と数えている。新しい6件は、正規化した極限、同じ一つの非零 \(\epsilon\) による実際の縮約系、元のヤコビ行列のすべてで全階数だった。最終階数の再試行・strip 基底の再試行はともに0。以前の再実行ログにある再試行は記録のまま残している。

正の13証明書は係数が原定義の有限格子内に収まる。整数行列の小行列式が素数を法として非零なら、その整数小行列式は非零であり、同じ整数因子で複素数上の全射性が従う。有限件の成功を無限族の証明へ外挿してはいない。

## 3. 一般的な拡張：core の幅と scalar 割当を自由にする

[PROOF.md](PROOF.md) に一般定理と全ての整数構成を記した。[独立幾何監査](audit_dynamic_proof/INDEPENDENT_GEOMETRIC_AUDIT.md) は、実際の因子から strip を消去する段階、rank-one 評価への移行、一つの \(\epsilon\) による所有者の分離、generic mark、複数 core ラベルの局所階数を再構成している。

\(a=2s,d=s-1\) とし、\(1\le h\le d\) を自由に選ぶ。

\[
W=m-h,\quad k=r-sW,\quad e=d-h,\quad
Q=h^2-k,\quad A=Q-eW.
\]

従来の最小の \(h\) に固定する必要はなく、\(k<s\) も幾何学的な前提ではなかった。以前その不等式を必要としたのは、割当の算術を簡略化する段階である。

幅2と幅3のブロックを二つの scalar 方向ごとに配り、ペア \(i\) の各方向の残余を

\[
R_{ij}=[A-4x_{ij}-6y_{ij}]_+
\]

とする。所有する core ラベルを \(z_i\) 個、対応する二成分 core 階数を \(M_i\)、一成分への射影階数を \(J_i\) とすると、完全な条件を満たす実際の構成について

\[
\delta_{\mathrm{gen}}
\le
\sum_{i=1}^{s}
\max\{0,\ R_{i0}+R_{i1}-M_i,\ R_{i0}-J_i,\ R_{i1}-J_i\}.
\]

この上界は、独立に仮定した任意の残余部分空間に対する計算ではない。実際の rank-one 因子の極限から導く。二方向の割当を独立に変えることと、\(k\ge s\) を許すことを新しい6件でも検査した。

また、[不均衡割当の定理](audit_divisibility/UNBALANCED_QUOTA_FEASIBILITY.md) は、固定幅 \(B\)・任意の二方向のブロック数について、個々の quota 変数を消去する。局所可否と四つの総量不等式で、指定した十分条件の構成が可能かを正確に判定できる。これはこの構成の最適化であり、真の generic rank の必要条件ではない。

## 4. 以前の無限族を全ての \(t\ge4\) へ拡張

次の族を、以前の \(5\nmid t\) という制限を外して処理できる。

\[
a=8t^2,\quad
m=(2t-1)(6t-5),\quad
r=t^2(6t-5)^2,\qquad t\ge4.
\]

選ぶ core は

\[
h=3t^2-t+1,\qquad k=9t^2.
\]

これは以前の最小 core より幅を2増やした選択である。\(3t^2\) 個のペアに2ラベルずつ、\(t^2\) 個のペアに3ラベルずつ割り当て、全 \(9t^2\) ラベルを使用する。\(H=h-1\) と置く。

奇数 \(t\) では残余を \((z_iH,z_iH)\) にする。偶数 \(t\) では各種類のペアを半分ずつに分け、\((z_iH+1,z_iH-1)\) とその逆を使う。これにより各方向の整数性と総量を保ち、全てのペアで

\[
R_{i0}+R_{i1}=M_i,\qquad R_{ij}\le J_i
\]

を満たす。残る式 \(2x_{ij}+3y_{ij}=(A-R_{ij})/2\) は、明示した偶奇調整と循環配置で全ての整数 \(t\ge4\) について解ける。上の generic corank 上界が直接0となり、整除性による丸めは不要になる。

例として \(t=5\) は \((a,m,r)=(200,225,15625)\)、\(t=10\) は \((800,1045,302500)\) を与える。これらの大きな形式の元の行列を全て実行したという意味ではなく、任意 \(t\) に対する記号的な証明の帰結である。

原定義の有限格子への接続も確認した。元の行列の \(N=am^2\) 次小行列式は総次数が高々 \(2N\)。非零多項式は格子 \(\{0,\ldots,2N\}\) 全体で消えないため、要求される Fin \((2am^2+1)\) の因子が存在する。一般階数の通常の次元下界と合わせて、上の \(r\) が正確な generic rank になる。

## 5. 共有 core の局所定理と、残る接続

[SHARED_CORE_RANK.md](literature_core/SHARED_CORE_RANK.md) は、同じ混合ラベルを複数の scalar 座標で使う局所モデルを扱う。行空間を

\[
K=\sum_{\ell}x_\ell\otimes J_\ell
\]

とし、座標集合 \(I\) への射影階数を \(M_I=\dim\pi_I K\) とする。各座標へ独立な rank-one 評価行を加え、残余次元を \(R_j\) としたとき、正確な局所 corank は

\[
\delta_{\mathrm{local}}
=\max_{I}\left(\sum_{j\in I}R_j-M_I\right).
\]

全ての \(R_j=R\) なら、generic な第一因子による射影階数の凹性から \([aR-\dim K]_+\) に簡約できる。証明は線形空間版の Hall 選択と小行列式の多重線形性による。

ただし、実際の相関した head/tail から、この局所定理が要求する「各 scalar 評価行の同時独立性」を保ちながら generic な共有第一因子を残せることは、まだ証明していない。ペアごとの独立した存在証明を並べても、この接続は得られない。

この点には実際の障害がある。既知の \(3\times3\times3,r=4\) の場合、縮約 core 行列は \(24\times15\)、非零位置には15列全てを覆う matching が存在するが、実階数は14である。1009と1013の両方で確認し、元の \(27\times36\) 行列でも階数26を得た。構造上の matching や総数だけで独立性を結論できない。

## 6. 文献照合による訂正

以前扱った \((6t+2,6t+3,6t+3)\) は、既知の Strassen の族 \((n-1,n,n)\)、\(3\mid n\) にそのまま含まれる。[Friedland の原論文](https://arxiv.org/pdf/0805.3777) §5、式(5.6)に明記されている。これを文献上の新しい被覆として数えてはいけない。

2026年11月25日公開の [Buczyński–Michałek, arXiv:2611.34052](https://arxiv.org/abs/2611.34052) も確認した。最大階数の漸近評価と \(r(k^2+k)\) 個への増幅が主な結果であり、割当命題が要求する正確な切上げ値を与える定理ではない。一般の平方形式についての不足は解消されない。定理番号、古典的な十分条件、増幅個数が目標個数を超える理由を [文献監査](literature_core/REVIEW.md) に記した。

## 7. Lean・受理状況・残る仕事

既存の MultiOwnerCoreArithmetic の [CI 47766726075](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47766726075) は、commit 17c0bac601a9186be80e4ffc329fb596bd12451d で build・kernel recheck・axiom audit の成功を確認した。ただし対象は局所的な算術補題であり、今回の幾何学的定理や元の親命題の検証ではない。

今回の新しい証明は紙上の証明と実行済み厳密計算の段階である。新しい Lean 実行・公式 checker・公式提出は行っていない。PR169348 は確認時に未マージであり、その子命題の受理は仮定していない。

残る中心課題は、任意の許容 \((a,m)\) で十分な core 幅と整数割当を必ず作る一般証明、共有 core の実際の因子への同時移行、任意の奇数第一軸、そして原定義までの形式化である。今回の無限族と局所定理が成立しても、これらの未解決部分は残る。

再実行方法は [REPRODUCE.md](REPRODUCE.md)、各ファイルの固定ハッシュは [SHA256SUMS](SHA256SUMS) を参照。
