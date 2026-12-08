# 2026年の concise-secant 論文との限定照合

確認日: 2026-12-08 JST。対象は Jakub Jagiełła–Joachim Jelisiejew, *Unrestrictions and concise secant varieties*, arXiv:2604.24879v3。

- arXiv version record: https://arxiv.org/abs/2604.24879
- 確認した本文: https://arxiv.org/html/2604.24879v3
- DOI: https://doi.org/10.48550/arXiv.2604.24879
- v1: 2026-04-27、v2: 2026-06-29、v3: 2026-09-19。

## 本文で確認した位置づけ

abstract、§1.1、§1.4.5、§1.5.2、Theorem 4.21、§4.5 / Lemma 4.22 と関連 bibliography を読んだ。全論文の全証明を再検証した記録ではない。

論文は concise secant `cσ_r` と ordinary secant `σ_r` の間の map `ρ` を構成する。`cσ_r` の期待次元は、像 `σ_r` が期待次元であることとは別である。Lemma 4.22 の仮定は

\[
r<s(\mathrm{Seg}),\qquad
s(\mathrm{Seg})=
\left\lfloor
\frac{\prod_i\dim V_i}{\sum_i\dim V_i-(d-1)}
\right\rfloor.
\]

この下で ordinary r-nondefectivity と `ρ` の generic finiteness が同値になる。§1.5.2 は一般的な Segre 非欠損予想をなお open problem として扱い、縮退した一つの tensor で零次元 fiber を示す方向を提案している。

## 今回の partial-secant / mixed-map との比較

以下は本監査の適用判断である。今回必要な

\[
T(2,b-1,c-1;t;E,0,0)
\]

には t 個の full tangent と、独立した E 個の A-only arms の rank が含まれる。上記 Lemma の generic finiteness はこの二つの count を持つ条件を直接評価する statement ではない。`cσ_r` の source dimension が分かっても `ρ` の fiber dimension が未評価なら image dimension は確定しない。従って本論文の枠組みを用いたとしても、今回の追加 arms や global mixed recovery に必要な別の論証が残る。

また Lemma 4.22 の strict subcritical hypothesis を、原予想の critical ceiling rank へ無条件に拡張していない。本論文から今回の residue theorem が既出とも、残る global budget / mixed-map が解決済みとも判断していない。

## 参考文献欄の確認範囲

同論文の [DK26] は Doležálek–Ken の二因子 Segre–Veronese、multidegree (1,2) の論文を指す。[Bal25] は Ballico の projective-line factor を含む partially symmetric setting の論文を指す。今回は bibliography 上の識別と対象の確認までで、これら二論文の theorem 全文を独立に照合したとは記録しない。その参考文献欄自体から、今回の三因子 multidegree (1,1,1) の mixed-arm assertion を推論していない。

## 状態判断の限界

2026-09-19版の一次論文が一般の Segre 非欠損問題を open と位置づけていることは、現時点の慎重な状態説明を支える。ただし、それだけで 2026-12-08 までの全公開文献を網羅したことにはならない。今回の exact residue result は、別途凍結された actual-factor 証明の独立レビューによって評価した。文献上の新規性や原 Friedland 予想の全解決は主張していない。
