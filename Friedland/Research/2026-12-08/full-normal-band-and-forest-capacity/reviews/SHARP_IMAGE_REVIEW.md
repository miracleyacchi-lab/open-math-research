# 固定共通第一因子の sharp image formula：独立最終原稿レビュー

2026-12-08 JST。

**対象原稿**：continuation_normal/SHARP_FIXED_NORMAL_IMAGE.md

**読取時の SHA-256**：
7b0eee2a46fd26bbbbeff7180930580fda3d9695f81a13430dc4a4d203448466

主原稿 continuation_normal/PROOF.md の SHA-256 は
84bf156d72afd622eafe57040324d81e8e5ac1eb078d2ff80b09233ae9c3dbd8
で変化していない。両ファイルの hash を実際に照合した。
原稿は編集せず、追加の有限検証も行っていない。

## 判定

root による着想、uniform_proof による議論段階の確認と執筆とは区別して、
上記 hash の最終原稿全体を独立に読んだ。
記載された仮定と範囲において、主張された image dimension、
intersection dimension、birationality、一般 fiber の記述に
論理的欠落を認めなかった。

対象は複素数上の
\[
\Phi:(\mathbf P(E))^q\dashrightarrow\operatorname{Gr}(q,V\otimes E),
\qquad([v_\alpha])_\alpha\longmapsto
\langle\ell_\alpha\otimes v_\alpha\rangle_\alpha
\]
である。\(\dim V=w\ge2,\ \dim E=u\ge1,\ 1\le q\le wu\)、
\(c=wu-q\)、固定された ordered tuple \((\ell_\alpha)\) は
任意の高々 \(w\) 個が独立である。rank \(q\) の定義域を \(\Omega\)、
像の閉包を \(Z\) とする。

## 1. 定義域と微分

\(q\le wu\) 個の label を \(u\) 個の slot に高々 \(w\) 個ずつ
配分できるため、\(\Omega\) の非空性は full-spark 条件から従う。
\(\Omega\) は滑らかな既約空間の稠密開集合である。

\(S\in\Phi(\Omega)\) について
\(F_\alpha=\ell_\alpha\otimes E\)、
\(d_\alpha=\dim(S\cap F_\alpha)\) とすると、projective tangent の
一つの因子の核は
\[
\ell_\alpha^{-1}(S\cap F_\alpha)/\mathbb C v_\alpha
\]
であり、その次元は \(d_\alpha-1\)。
各因子の微分 rank は \(u-d_\alpha\) になる。

異なる因子の微分は、\(S\) の独立な基底
\(\ell_\alpha\otimes v_\alpha\) の別々のベクトル上に値を持つ。
したがって像同士が独立であり、
\[
\operatorname{rank}(d\Phi)=\sum_\alpha(u-d_\alpha)
\]
という加法性は正しい。単に rank の上界を加えているわけではない。

包含される一つの行と ambient dimension inequality から
\(d_\alpha\ge\max(1,u-c)\)。
ゆえに微分 rank は高々 \(q\min(u-1,c)\)。

## 2. 下帯での最小 intersection

\(c\ge u-1\) は \(q\le u(w-1)+1\) と同値である。
固定 label beta を第一 slot に置き、第一 slot に最大 \(w\) 個、
他の slot に最大 \(w-1\) 個の label を割り当てる容量計算は正しい。

beta の ell は第一 slot の span に入り、他の各 slot の span には
full-spark 条件によって入らない。そのため
\(S\cap F_\beta\) はちょうど beta の一つの行の span になる。
空 slot があってもこの議論は成立する。

この最小 dimension 条件は \(\Omega\) 上の非空開条件である。
すべての beta の条件を同じ既約 \(\Omega\) で交差することにより、
全 label で \(d_\alpha=1\) を同時に得る。
証人を label ごとに別々に取った段階と、同時性の結論が適切に区別される。

## 3. 上帯での quotient 全射性と image dimension

\(0\le c<u\) では、\(c\) 個の slot が \(w-1\) 行、
\(u-c\) 個の slot が \(w\) 行を持ち、beta を full slot に入れられる。
deficient slot の各一次元 quotient は beta の ell と対応する
\(E\) 座標から独立に得られる。
したがって \(F_\beta\to(V\otimes E)/S\) は全射で、
\(d_\beta=u-c\)。

同じ有限個の非空開条件の交わりにより全 label で同時に成立する。
下帯・上帯を合わせて一般点では
\[
d_\alpha=\max(1,u-c),\qquad
\dim Z=q\min(u-1,c).
\]
最後の等号に使う「像次元＝一般微分 rank」は標数0で適用できる。
dominance の判定 \(c<u\) も target dimension \(qc\) との比較から従う。

## 4. Birationality の量化

\(c\ge u-1\) では \(\dim(S\cap F_\alpha)=1\) が
像の閉包 \(Z\) の非空開部分でも成立する。
理由は、\(\dim(S\cap F_\alpha)\ge1\) が閉条件として像の閉包まで
保たれ、その最小値1を実際の像で達成したからである。

constant-rank locus では intersection line が代数的に変わるので、
\[
S\longmapsto
\bigl[\ell_\alpha^{-1}(S\cap F_\alpha)\bigr]_\alpha
\]
は rational inverse を与える。復元した tuple が独立になることは、
その wedge が非零である開条件へ縮めれば保証される。
したがってこれは generic finiteness だけでなく birationality の証明である。

境界 \(c=u-1\) では dominance も成立するため、
Grassmannian 全体への birationality が得られる。
ordered labels が固定されているので、因子の置換による余分な次数もない。

## 5. 一般 fiber の実在と正確な形

\(c<u\) の Grassmannian で、
\(\dim(S\cap F_\alpha)=u-c\) が全 alpha で成立する locus は非空開である。
そこで intersections は rank \(u-c\) の vector bundle になる。

原稿 Section 6 はさらに
\[
\bigotimes_\alpha(S\cap F_\alpha)\longrightarrow\bigwedge^qS
\]
という bundle morphism が非零である開集合へ制限する。
これは実際に達成した独立 tuple により非空。
非零 multilinear map には非零値を与える pure tuple が存在するので、
この開集合の各 \(S\) に fiber が実在することも保証される。
単に intersection dimension だけから実在を推論してはいない。

fiber は厳密に
\[
\left\{([v_\alpha])\in
\prod_\alpha\mathbf P\bigl(\ell_\alpha^{-1}(S\cap F_\alpha)\bigr):
\bigwedge_\alpha(\ell_\alpha\otimes v_\alpha)\ne0\right\}.
\]
したがって \(\prod_{\alpha=1}^q\mathbf P^{u-c-1}\) 内の非空開集合であり、
次元は \(q(u-c-1)\)、既約かつ有理である。
条件は一つの共同 wedge 条件であり、各因子の開集合の単なる直積だとは
記載していない。この区別は正しい。

## 6. 端点と結論の限界

- \(q=1\)：像は固定 \(F_1\) 内の projective space となり、式と整合する。
- \(u=1\)：source は一点、image dimension は0。
  \(q=w\) の場合だけ target Grassmannian も一点で dominance が成立する。
- \(c=0\)：target は \(S=V\otimes E\) の一点で、fiber は元の \(\Omega\)。
- \(c=u-1\)：一般 fiber は一点で、birational inverse と一致する。

この補足は固定共通第一因子の span map の sharp な像次元を与える。
normal map の下帯で一般 plane を自由に仮定できると主張するものではなく、
Friedland 原予想や \(q>w(w-1)\) の normal-map 範囲の解決でもない。
追加テスト、Lean 形式化、公式受理をこのレビューの成果として数えない。
