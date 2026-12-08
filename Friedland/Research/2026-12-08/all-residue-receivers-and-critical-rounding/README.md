# 全剰余類の局所補間と、元の臨界点数における最適配分

2026-12-08 JST。複素数体上の研究継続記録。証明本文、有限基底の厳密な証明書、
独立な再構築、適用範囲の算術証明を区別する。Friedland 予想全体および担当する
任意の奇数幅の正方形問題は未完であり、幾何部分の Lean 形式化・公式提出・
公式受理を主張しない。

## 1. 今回の到達点

\(f_3(b,c,t,E)\) を、次元 \((3,b,c)\) における \(t\) 個の一般の
rank-one 点の full tangent と、\(E\) 個の追加の第一因子方向の腕
\(A\otimes u_e\otimes v_e\) を合わせた空間の余法線次元とする。
添字はベクトル空間の次元であり、射影次元ではない。
\([x]_+=\max(x,0)\) と書く。

今回の主定理は、すべての
\[
s\in\{1,2\},\qquad n\ge2,\qquad b,c\ge2n+s+2,\qquad E\ge0
\]
について
\[
\boxed{f_3(b,c,3n+s,E)
=[3bc-(3n+s)(b+c+1)-3E]_+}
\]
を与える。既存の \(s=0,\ n\ge1,\ b,c\ge2n\) の定理と合わせて用いる。
有限個の次元での数値一致から無限範囲を推定してはいない。

| 内容 | 本文 |
|---|---|
| 一般の \(b,c,n,E\) への合成 | [RESIDUE_RECEIVER_PROOF.md](residue_receiver_continuation/RESIDUE_RECEIVER_PROOF.md) |
| 4/5点の基礎部分と54基底からの一様成長 | [ANCHOR_UNIFORM_PROOF.md](residue_receiver_continuation/ANCHOR_UNIFORM_PROOF.md) |
| 二次元部分の一括処理、成長系、三次元部分 | [POOLING_AND_GROWTH.md](residue_pooling_continuation/POOLING_AND_GROWTH.md) |
| 元の臨界問題の範囲、最適配分、障害 | [PROOF.md](critical_rounding_continuation/PROOF.md) |
| 最後に必要な実際の線形写像 | [REMAINING_ACTUAL_MIXED_MAP.md](residue_pooling_continuation/REMAINING_ACTUAL_MIXED_MAP.md) |

一つの4/5点の部分にだけ余法線次元の3による剰余を残す。
その他の部分は三条件ずつ正確に消える構成にし、最後の部分では飽和直前と
飽和時の両方の階数を保証する。異なる部分が使う標点の因子は同一の変数の組である。
非零小行列式をこの共通のアフィン空間へ引き戻し、その積が非零であることを使う。
自由な抽象行列へ置き換えて独立性を仮定する操作は含まない。

## 2. 元の問題の floor と ceil の双方を包含

奇数 \(a\ge9,\ m\ge a\) に対して
\[
L=2(m-1),\quad
r=\left\lceil\frac{am^2}{a+L}\right\rceil,\quad
H=m^2-r,\quad \sigma=r(a+L)-am^2
\]
とおく。算術稿 R1--R8 は
\[
\left\lfloor\frac{2H}{L}\right\rfloor,\quad
\left\lceil\frac{2H}{L}\right\rceil,\quad
\left\lfloor\frac{3H}{L}\right\rfloor,\quad
\left\lceil\frac{3H}{L}\right\rceil
\]
のすべてが、該当する実際の二次元・三次元局所定理の範囲に入ることを証明する。
長さの比 \(m/a\) や点数の合同類に関する局所入力の穴は、この用途では残らない。

\[
t_2=\left\lceil\frac{2H}{L}\right\rceil,\quad
t_3=\left\lceil\frac{3H}{L}\right\rceil,\quad
p=\frac{a-3}{2},\quad d_0=(-a)\bmod3,\quad g_0=\frac{a-2d_0}{3}
\]
とすると、すべての \(a=2D+3G\) における独立飽和の最小点数は
\[
\boxed{C_*=\min\{pt_2+t_3,\ d_0t_2+g_0t_3\}.}
\]
\(C_*\le r\) なら元の full tangent が全空間を張り、期待 generic rank が得られる。
この十分条件に未証明の局所最大階数の仮定はない。
逆向きの必要性は、この独立分割という構成方式についての主張である。

## 3. まだ残る全体の問題

完全に点数予算を使い切る \(\sigma=0\) の場合、
\[
C_*\le r\ \Longleftrightarrow\ a\mid3r\
\Longleftrightarrow\ \gcd(a,m-1)\in\{1,3\}.
\]
一般の第一因子分割でも、独立飽和には各ブロック次元が
\(\gcd(a,m-1)\) の倍数であることが必要である。
これは原予想の反例ではなく、構成の制限である。
障害を説明する既知の族が、長い因子を分割する保存済み証明で既に解かれている
ことも、算術稿で明記している。

混合点を \(k\) 個取り、残りの純粋点を各ブロックに \(n_i\) 個ずつ置く場合、
必要な次元条件は
\[
\sum_i[Ln_i-d_iH]_+\le\sigma.
\]
算術稿は、この条件に残る点数配分を高々4つの整数区間の判定へ還元する。
実際の共有因子からできる写像
\[
\Phi:\bigoplus_iK_i\longrightarrow
\bigoplus_{\ell\ {\rm mixed}}(y_\ell^\perp\oplus z_\ell^\perp)
\]
の単射性は、別に証明する必要がある。その成分、因子の共有、
\(\ker\Phi\) が元の余法線空間に等しいことを残余写像稿に明記した。
今回の局所定理だけから単射性を推論してはいない。

## 4. 検証の実際の範囲

主定理の有限入力は54個の基礎配置、12個の成長系、2個の一括処理系の計68種類。
同じ整数因子を法1009と法1013で検証し、採用する136件の証明書を固定した。
別実装で法1009の158個の小行列式を実因子から再構築した。
内訳は基礎配置144個、成長系12個、一括処理系2個である。
一つの素数で整数小行列式が非零なら、複素数体上でも非零である。

初期の7個の特別な基礎配置の階数低下と、一つの成長系の因子の偶然の一致は保存し、
明示的な修正と採用証明書を区別した。これらを一般的な欠損とは呼ばない。
採用範囲外の \((3,5,3)\)、4点、追加3腕の系には別の記号的障害がある。
その44次小行列式も独立に再構築したが、主定理の依存先にはしていない。

算術の照合は8個の指定例、24個の独立な動的計画法との比較、
12個の整数区間判定を含む。無限範囲の結論は本文の記号的証明に基づく。
最終稿の hash を固定した数学レビューは
[residue_literature_audit](residue_literature_audit) にある。
根の再確認は [ROOT_REVIEW.md](ROOT_REVIEW.md)、
全体の記録は [VERIFICATION.json](VERIFICATION.json) を参照。

## 5. 再現方法と証明書

主リポジトリには証明、生成コード、採用 index、短い検証記録、hash を保存する。
生の184件の証明書は既存失敗・探索対照も含め、別の二つの保存ファイルへ保全した。
両方を独立に読み戻し、各ファイルおよび全メンバーを照合済み。
同じ保存サービス上の別ファイルであり、独立した二事業者への保存とは主張しない。
記録は [BACKUP_VERIFICATION.json](BACKUP_VERIFICATION.json) と
[RAW_CERTIFICATE_MANIFEST.json](RAW_CERTIFICATE_MANIFEST.json) にある。

採用証明書と必要な初期失敗は、アーカイブなしでも生成コードから再構築できる。
package root で、Git checkout の外に新しい出力先を指定する。

~~~sh
python3 regenerate_certificates.py --out /tmp/friedland-residue-replay
~~~

Python と NumPy を使用する。生成器・修正コード・採用 index の hash、
受理する136件の証明書の bytes、独立な再構築を順に確認する。
古い探索記録のすべてを主定理の検証に混ぜることはしない。
書き出すデータを主リポジトリへ追加する必要はない。

## 6. 先行研究と継続履歴

Friedland の原予想は *On the generic and typical ranks of 3-tensors*,
arXiv:0805.3777v5、Conjecture 5.1 による。
今回の構成は Abo--Ottaviani--Peterson,
*Induction for secant varieties of Segre varieties*,
Trans. AMS 361 (2009), 767--792、Definition 3.2、
Theorems 3.4--3.5、Proposition 3.17 の方法と既知の小基底を使う。
その方法や既知の小基底を今回の新発見と数えない。

一次資料の適用範囲は
[PRIMARY_LITERATURE_AND_RESIDUES.md](residue_literature_audit/PRIMARY_LITERATURE_AND_RESIDUES.md)、
2026年9月版 Jagiełła--Jelisiejew の限定確認は
[STATUS_SUPPLEMENT_2604_24879_V3.md](residue_literature_audit/STATUS_SUPPLEMENT_2604_24879_V3.md) に記録する。
世界的な文献網羅や初出性は認証していない。通常の secant の定理を、
今回の追加の腕を持つ部分接空間の定理へ無条件に置き換えてもいない。

開始時に 749380d から ba66760 への更新を取り込み、統合前に b50de60 まで進んだ。
追加の Friedland compact recovery 記録と保存指針を読んだ。
これらは今回の数学的依存を変更しない。
同時に追加された他問題の成果と既存の H1 提出記録は保持した。
今回、その公式受理状況を改めて認定したという意味ではない。

最終統合前には 74fc395 の reciprocal/rational grid の追加も取り込み、
証明全文、検証記録、算術 Lean の範囲を読んだ。その新しい \(n=5\) の帰結は
今回の正方形領域では \(m=2a+1\) を扱う。
\((a,m)=(11,23)\) はその格子構成で扱えるが、今回の独立配分条件は
\(C_*=107>r=106\) となる。両者は相補的であり、独立配分条件の失敗を
未解決形式や予想の反例と同一視しない。新しい格子証明書は今回再実行していない。

反映時の同時更新 04cf298 の H1 候補復元記録も保持した。新しい説明文を読み、
生成器の識別情報を記録したが、今回その Lean 候補を検証・提出したものではない。
