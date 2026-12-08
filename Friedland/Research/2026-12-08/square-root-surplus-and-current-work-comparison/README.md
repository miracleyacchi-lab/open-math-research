# Friedland予想：平方根余剰の拡張と進行中研究との比較

更新日：2026-12-08（日本時間）。

**今回は外部の提出状況を比較したうえで、本体の証明を進めた。**
奇数 \(a\ge49\) について、一方の幅の偶奇で成立する尾部の開始点を
\(a^2+O(a)\) から
\[
a^2-\sqrt2\,a^{3/2}+O(a)
\]
へ改善した。別の偶奇についても、臨界点数の増分が正しく合う連続帯域を追加した。
これらは特定の有限個の計算からの外挿ではなく、一般の \(a\) に対する記述された論証である。
全ての許容 \(m\ge a\) を含む担当親命題は未解決であり、新しい幾何のLean検証は行っていない。

## 対象

\[
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil
\]
とする。求めるのは、ちょうど \(R_a(m)\) 個の固定因子 \(x_t,y_t,z_t\) を先に選び、
三種類の接空間の和が全ての複素 \(a\times m\times m\) テンソルを張ることである。
最後に元の接行列の一つの非零小行列式に格子補題を適用し、
因子を \(\operatorname{Fin}(2am^2+1)\) に取る元の量化子も保つ。

担当命題は
Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2。
元の除外条件・正確なLean文は baseline/sources/ASSIGNED_PARENT_CONTEXT.lean に保持している。

## 今回の数学的前進

\(a=2s+1,\ \rho=s-1\) とし、
\[
T_\rho=
\min\left\{
\left\lfloor\frac{1+\sqrt{4\rho-3}}2\right\rfloor,
\left\lfloor\frac{\rho-14}{3}\right\rfloor
\right\},\qquad
G=\rho+T_\rho-((a+\rho+T_\rho)\bmod4).
\]
全ての正の \(\gamma\le G,\ a+\gamma\equiv0\pmod4\) について、
実際の因子による普遍的な全残余次元検出を証明した。
任意の残余平面ごとに、それを検出する頭部が存在するという量化子であり、
一つの頭部が全平面を同時に単射にするという主張ではない。

\[
Z(g)=as^2-\frac{a+g}{4}(a+2s-2),\qquad
M(g)=s+2\left\lceil\frac{Z(g)}g\right\rceil
\]
とおくと、全ての \(m\ge M(G),\ m\equiv s\pmod2\) が元の臨界点数で成立する。
加えて、反対偶奇で
\[
R_a(m)-R_a(m-1)=s+1
\]
なら既存の幅一境界補題で成立する。より具体的には、許容 \(2<g\le G\) ごとに
\[
M(g)\le m<
\frac{a(a-2)^2}{2(g-2)}-\frac{a-2}{2}
\]
という連続する整数幅全体を覆う。

| a | 以前の同じ偶奇の開始点 | 新しい開始点 | 対象の偶奇 | 最初の全偶奇連続帯域 |
|---:|---:|---:|---|---|
|57|3166|2754|偶数|2754〜2945|
|65|4130|3654|偶数|3654〜3877|
|67|4257|3793|奇数|3793〜4011|
|101|9656|8950|偶数|8950〜9289|
|201|40102|37096|偶数|37096〜37804|
|1001|1000502|961928|偶数|961928〜965650|

以前の全偶奇尾部 \(m\ge\lceil a^2+9a/2+64\rceil\) も引き続き有効である。
新しい一方偶奇の漸近境界を、そのまま全偶奇の境界とは扱わない。

## 証明の要点

Ferrers射影のセル数が \(n=\rho+u\) なら、
\(u(u-1)<\rho\) から \(n>u^2\)。
幅と高さの両方が \(u\) 以下ではセル数が足りないので、
向きを選んで \(w\ge n-\rho+1\) とできる。
これで既存の逆向きラベル配置を \(O(\sqrt a)\) 個の追加セルまで伸ばせる。

実際のtailの範囲、零係数を避ける一段のずらし、高次数の補間剰余、
応答の独立性、増える第一因子レベルに対する入射次元不等式を確認した。
その後はBorel固定点論証、前回の制限なし変形、期待core階数、
\(\gamma q-Z=R_a(m)(a+2m-2)-am^2\) を使う。
切り上げに伴う余剰の変化は全て、その時点の正確な \(\gamma\) で処理する。

## 混合写像についての一般補題

ペンシル \(P_0+\lambda P_1:W\to Q\) が
全ての \(\dim S\le d\) の部分空間を、それぞれある \(\lambda\) で単射に検出する条件は、
係数行列
\[
T_d:W^{\oplus d}\to Q^{\oplus(d+1)}
\]
の単射性と同値である。\(\dim W=d\) は仮定しない。

元の局所制約と、他群の実際の像を同じ係数で繰り返して組み込む行列
\(\mathcal J_d\) を構成し、この普遍条件を局所核の次元が下がる変形へ移す開条件にした。
必要な寸法条件は \(d\dim W\le(d+1)\dim Q\)。
ただし、全ての残る形式で \(\mathcal J_d\) が単射となる実際の因子はまだ構成できていない。

座標特殊化の系は、有効群 \(d_G>0\) の特殊核の和だけを対象とする。
一般点では零の非有効群も、特殊点では核が増える可能性がある。
この区別を独立レビューで修正し、実際の共有因子の負例を追加した。

## 進行中研究との比較と利用

現在の公式案内の参照先は lefttosolve2/open-math-agents。
本問題、担当枝、近い還元枝と更新順30件の提出物から関連性の高いものを比較した。
世界中の文献や全子孫の完全網羅を主張する調査ではない。

- PR186099、PR219231：採択済みの正方形還元と四切片の有界因子witness。
  共通の実パラメータに依存する有限個の全射条件を非零多項式の積で両立させる補題を確認し、
  本証明の共通因子を保つ有限rank条件に利用した。
- PR220977：採択済みのodd paired marking。
  正確な臨界等式と通常のmarked specimenを仮定する。
  その条件を一般のmixed armsへ無条件に置き換えていない。
- PR187667、PR187396、PR190253、PR200324：未マージの関連証明候補。
  著者のローカル成功の記載と、公開側の採択を区別した。
- PR169348：APIでopenかつmerged=falseを再確認。採択済みの補題として使っていない。

[比較の全文](external/EXTERNAL_PROGRESS_COMPARISON.md) と
[PR状態・保存原本の記録](external/SOURCE_MANIFEST.json) を参照。
外部への投稿・コメント・提出は行っていない。

## 読み方と再現

- [PROOF.md](PROOF.md)：新しい四つの論証と前回の統合証明を、原文のまま一つに収録。
- [SQRT_TAIL_AND_BORDER_BANDS.md](root/SQRT_TAIL_AND_BORDER_BANDS.md)：臨界点数と幅の正確な結論。
- [SQRT_SURPLUS_UNIVERSAL_DETECTORS.md](geometry/SQRT_SURPLUS_UNIVERSAL_DETECTORS.md)：平方根余剰の幾何。
- [UNIVERSAL_PAIR_TRANSFER.md](mixed/UNIVERSAL_PAIR_TRANSFER.md)：普遍ペンシルと変形。
- [NU3_TRANSFER_LIMITS.md](geometry/NU3_TRANSFER_LIMITS.md)：反対偶奇へ単純移送できない正確な理由。
- [ROOT_VERIFICATION.md](ROOT_VERIFICATION.md)：検証、独立レビュー、修正と限界。
- [REPRODUCE.md](REPRODUCE.md)：実行手順。
- [SOURCE_MANIFEST.json](SOURCE_MANIFEST.json)：前回スナップショットと追加出典の固定版。
- [OPEN_TASKS.md](OPEN_TASKS.md)：残る数学的義務。

前回の保存内容は baseline/ に無変更で含めてある。
有限計算のPASS、数学的レビュー、Lean kernelの検証、外部採択は別々に記録している。

