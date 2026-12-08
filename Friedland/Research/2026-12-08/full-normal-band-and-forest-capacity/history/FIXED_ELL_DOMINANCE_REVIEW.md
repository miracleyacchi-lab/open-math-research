# 固定 full-spark ell の支配性と Rado 適用の独立レビュー

2026-12-08 JST。提案者 uniform_proof / root の証明を、定義と量化を固定して
独立に点検した。以下の範囲では論理的欠落を認めなかった。
このファイルは研究記録であり、原本証明・repository を変更しない。

直接読んだ証明は continuation_normal/PROOF.md、
SHA-256 84bf156d72afd622eafe57040324d81e8e5ac1eb078d2ff80b09233ae9c3dbd8。
その Lemma 1、Lemma 2、actual chart への pullback を個別に確認した。

## 1. 記号と正確な局所命題

体は \(\mathbb C\)。\(\dim L=w\)、\(\dim E=u\) とし、
\[
q=wu-c,\qquad0\le c\le u-1,\qquad q\ge w.
\]
\(\ell_1,\ldots,\ell_q\in L\) を固定し、どの \(w\) 個も独立とする。
この条件を full-spark と呼ぶ。

\[
\Phi:E^q\dashrightarrow\operatorname{Gr}(q,L\otimes E),\qquad
(v_\alpha)_\alpha\longmapsto
S=\langle\ell_\alpha\otimes v_\alpha:1\le\alpha\le q\rangle
\]

は支配的である。定義域は表示した \(q\) 行が独立な開集合である。
ell は全体を通じて固定され、root ごとに変更してよいとはしない。

## 2. 各 alpha の非空開条件

固定した alpha に対し、ラベル \(1,\ldots,q\) を \(u\) 個の slot に
分ける。\(c\) 個の slot に \(w-1\) ラベルずつ、残る \(u-c\) 個に
\(w\) ラベルずつ入れる。総数は
\(c(w-1)+(u-c)w=wu-c=q\)。
\(u-c\ge1\) なので alpha を full slot に入れられる。
slot \(h\) のすべての \(v_\beta\) を同じ基底ベクトル \(e_h\) とする。

各 slot の ell は相異なり、full-spark 条件から各 slot 内の行は独立。
異なる slot は独立な直和成分に入るので \(\dim S=q\)。
full slot は \(L\otimes e_h\) 全体を張る。deficient slot は
ある超平面 \(H_h\otimes e_h\) を張り、alpha はその slot に含まれない。
したがって、その \(w-1\) ラベルに alpha を加えた \(w\) 個の
full-spark 条件から \(\ell_\alpha\notin H_h\)。ゆえに

\[
S+(\ell_\alpha\otimes E)=L\otimes E. \tag{1}
\]

独立性と(1)は minor の非消滅による開条件であり、今の配置が
それぞれの alpha について非空な証人となる。

## 3. 同時性と微分

すべての alpha の条件は**同じ既約空間 \(E^q\)** 上の非空開条件である。
有限個の交わりは非空である。各 alpha に使った特殊な証人を
互いに同じものと仮定してはいない。

その交わりの点で、\(s_\alpha=\ell_\alpha\otimes v_\alpha\) は
\(S\) の基底をなす。Grassmannian の接空間を
\(\operatorname{Hom}(S,(L\otimes E)/S)\) と同一視すると

\[
d\Phi(\delta v_1,\ldots,\delta v_q)(s_\alpha)
 =\ell_\alpha\otimes\delta v_\alpha\bmod S. \tag{2}
\]

(1)より、各基底ベクトルの像を quotient の任意の値にできる。
さらに \(\delta v_\alpha\) は alpha ごとに独立に変えられる。
したがって(2)は全射である。標数0の微分判定から \(\Phi\) は支配的。
\(c=0\) は target Grassmannian が一点となる自明な場合も含む。

## 4. 複数 root と Rado の正確な役割

まず \(k\ge u\) とする。\(\dim K=k\) の空間中に
\(u\)-次元部分空間 \(U_1,\ldots,U_p\) を選び、すべての
\(J\subseteq\{1,\ldots,p\}\) で

\[
\dim\sum_{j\in J}U_j=\min(k,u|J|) \tag{3}
\]

を満たすようにする。一般の \(U_j\) で成立する。より明示的には、
full-spark な \(k\times pu\) 行列の列を \(u\) 個ずつ分けて
span を取ればよい。\(pu<k\) なら全 \(pu\) 列の独立性で十分。

\(F_j=L\otimes U_j\) とおくと
\(\dim\sum_{j\in J}F_j=w\min(k,u|J|)\)。
各 \(F_j\) から独立に \(q\) ベクトルずつ選ぶ場合の最大総 rank は、
Rado の独立部分 transversal の公式により

\[
\min_{J\subseteq[p]}
\left(q(p-|J|)+w\min(k,u|J|)\right). \tag{4}
\]

Rado を全 \(pq\) ラベルに適用したとき、ある root を subset に
含めるなら、その \(q\) ラベルをすべて含めた方が目的値を小さくする。
これが(4)への正確な縮約であり、単に全体次元だけを数えてはいない。

\(n=|J|\) とする。\(un\le k\) なら(4)の項は
\(pq+(wu-q)n\ge pq\)。\(un\ge k\) なら
\(wk+q(p-n)\ge wk\)。\(n=0\) は \(pq\) を与え、
\(wk\le pq\) の場合は \(k\le pu\) なので \(n=p\) が \(wk\) を与える。
したがって(4)は

\[
\min(pq,wk). \tag{5}
\]

この最大 rank を達成し、各 root 内でも rank \(q\) となる条件は、
\(\prod_j\operatorname{Gr}(q,F_j)\) の非空開集合になる。

Section 3 の span map は**同じ固定 ell** に対して各 root で支配的である。
それらの積も支配的なので、今の非空開集合を
\(\prod_jU_j^q\) に引き戻せる。この手順で得られるのは
\(\ell_\alpha\otimes v_{\alpha j}\) という実際に許された行であり、
構造を無視して一般行列へ置換していない。

## 5. normal map へ戻す際の端点

今回必要なのは \(u=w-1\) で、
\[
(w-1)^2<q\le w(w-1).
\]
このとき \(c=w(w-1)-q\) は \(0\le c\le u-1\) を満たす。

\(k<u\) では上の \(u\)-plane は置けない。しかし
\(q>(w-1)^2>wk\)（\(k\le w-2\)）なので、一つの root について
\(k\) 個の slot に \(w\) ラベルずつ入れ、
各 slot で相異なる ell を使えば \(wk\) 行が独立となる。
余る行は0にしてよい。これで source の full rank を直接得る。

先行 shared-slot 構成は
\(w\le q\le w(w-2)+1=(w-1)^2\) を既に扱う。
両者の間に整数の空白はない。
\(1\le q<w\) は既存 shared-normal-chart の範囲である。

actual normal chart への接続には、先行証明のゼロ和 lift をそのまま使う。
\(A_j\mathbf1=0\)、\(A_j:E_{\rm coord}\to U_j\) 全射、
\(\ell_\alpha(\mathbf1)\ne0\) とし、所望の \(v_{\alpha j}\) の原像
\(n_0\) を
\[
n=n_0-\frac{\ell_\alpha(n_0)}{\ell_\alpha(\mathbf1)}\mathbf1
\]
に補正して \(m_i=\ell_{\alpha i}n_i\) と置く。
実際の微分行は \(\ell_\alpha\otimes v_{\alpha j}\) になる。
ell の座標と座標和を非零にする条件は、正の相異なる node による
Vandermonde 配置と両立する。

この像次元定理は、Friedland 原予想全体や割当親全体の解決とは別である。

## 5a. 原稿の初等的 Lemma 2 の追加点検

原稿は Section 4 の Rado 経路の代わりに、次の完全に初等的な証人を使う。
\(E=\bigoplus_jE_j,\ \dim E_j=u,\ d=pu-k>0\) とし、
\(E^*\to D^*\) の全 \(pu\) 個の座標像 \(\rho_{jh}\) を full-spark
にする。dual に \(D\subset E\) を得て、\(L:E\to E/D\) とする。
各 root の \(c\) 個の方程式は相異なる local coordinate \(h<c\) を使う。
最初の \(M=\min(pc,wd)\) 個の方程式に、global index \(b=jc+h\) から
\[
F_{jh}=z^*_{\lfloor b/d\rfloor}\otimes e^*_{jh}
\]
を割り当てる。残りは \(z_0^*\otimes e^*_{jh}\) とする。

点検した事項は以下である。

- \(M\le wd\) により \(V^*\) の座標 index は必ず0から \(w-1\) に入る。
- root ごとの方程式は local coordinate が異なるので独立であり、
  各 kernel は確かに \(q=wu-c\) 次元。
- \(V\otimes D\) 上の選択方程式は座標ごとに高々 \(d\) 個で、
  相異なる \(\rho_{jh}\) の full-spark 条件により独立。
  異なる座標成分の間でも独立なので restriction rank は \(M\)。
- よって共通 quotient による像次元は
  \(pq-wd+\min(pc,wd)=\min(pq,wk)\)。
- \(c=0\) は方程式なしとして同じ計算が成立する。
  \(k\ge pu\) は \(L\) を単射にする別の枝で扱われる。
  \(k<u\) も quotient により自動的に扱われる。

この Lemma 2 は一つの固定 \(L\) と、product Grassmannian 上の非空開条件を
与える。Lemma 1 の product dominance でそれを実際の共有 ell の行へ
引き戻す順序も正しい。ここで \(L(E_j)\) の次元が \(u\) 未満に落ちても、
actual lift が要求するのは次元が \(w-1\) 以下であることだけなので問題ない。

原稿 Lemma 1 の必要性も確認した。独立な行の各 \(v_\alpha\) を個別に
非零スカラー倍する \(q\)-次元 torus が fiber に入るため像次元は
高々 \(q(u-1)\)。Grassmannian の次元は \(qc\) なので、
\(c\ge u\) で支配性は不可能。したがって \(c<u\) はこの span map に
ついて sharp である。下帯には既存の直接構成を使っているため、
必要性と全範囲の像次元定理は矛盾しない。

## 6. 先行定理との差

[Friedland, arXiv:0805.3777v5, Theorem 6.3](https://arxiv.org/html/0805.3777v5)
は、\(m,n\ge2\)、
\((m-1)(n-1)+1\le d\le mn-1\) に対し、一般の
\(d\)-plane in \(\mathbb C^{m\times n}\) が rank-one matrices で
張られることを述べる。今回の上帯はこの数値範囲内にある。
しかし、その記述だけでは一方の factor を
指定した共通 full-spark tuple に固定した量化は得られない。
Section 2--3 の固定 ell の微分証明が、その不足を明示的に埋める。

Rado の定理は既知の独立 transversal 定理である：
[R. Rado, A theorem on independence relations, QJM 13 (1942), 83--89](https://doi.org/10.1093/qmath/os-13.1.83)。
今回の新たな構造的義務は Rado 自体ではなく、その適用先となる一般
root span を共通 ell の実際の行で支配的に実現することである。
