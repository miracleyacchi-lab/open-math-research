# Original square への条件付き bridge：独立レビュー

2026-12-08 JST。対象は continuation_normal/BRIDGE_TO_ORIGINAL.md、
SHA-256 aa448135a043d952094085df012586149f4725b75701c7cce04eb83266b7a133。
原稿・repository を変更せず、新しいテストも行っていない。
記載された7依存先の hash、および「published copy と同一」とする
normal / cuts の2組の内容 hash は、原稿の値と一致した。

**判定**：この原稿は必要な追加仮定を保持した条件付き bridge を記しており、
弱い既知結果によって未証明の段階を埋めている箇所は認めなかった。
元の親問題の全解決を結論しないという scope も適切である。

## Marked/free-column composition

依存先 D の該当節を直接照合した。marked-only corank が
\(\lfloor th_0/d\rfloor\) と \(\lceil th_0/d\rceil\) の両方で exact
であること、独立な marked \(C\) columns のための \(c_0\ge t\)、
および実際の product dominance が保持されている。
ゼロ余りの別処理で dominance が不要になる場合と、
marked-only premise 自体を捨てることは区別されている。

\(n=db-t\)、\(t=(d-1)(b-1)+1-h_0\) を代入すれば
\[
th_0+n(c_0-t)=dbc_0-t(d+b+c_0-2).
\]
さらに \(b=c_0=m,\ E=r-t\) なら signed corank は
\[
dm^2-t(d+2m-2)-d(r-t)=d(m^2-r)-(2m-2)t=dH-Lt.
\]
したがって原稿の local gate は正しい。

\(1\le h_0<d\) より
\[
t\ge(d-1)(m-2)+1\ge2m-3>m
\]
が \(d\ge3,\ m\ge4\) で成立する。この unshifted route が
square width で marked-column 条件に反することは厳密である。
例の \(d=b=8,t=19\) は一般 normal chart の実例として読める。
なおこの例は \(h_0=31\) でもあるため、unshifted composition の
\(h_0<d\) も満たさない。原稿はこの例に composition を適用していない。

## 共通因子の同時性

局所群の own first factors と全 label の long factors を持つ
一つの既約 global parameter space へ各局所 minor を引き戻す手順は正しい。
局所データへの射影は許容変数を自由に残すので、各非零 minor の pullback
は非零であり、その積も非零となる。別々の一般 long factors を
同一視しているわけではない。変数群の次元や点数が異なる場合でも、
各局所定理の仮定を満たす限りこの common-open 議論は有効である。

## Scalar / noncommutative と forest の義務

実際の radial quotient の上で、元の full tangent は
\(\sum_i\dim U_i=aH\) の selected-square map の非零 determinant と
同値である。quiver の actual representation と指定 weight の
orbit semigroup が保持されている。全 subspace に対する semistability
不等式から得られるのは weight のある正整数倍・matrix blowup であり、
scalar first factors の存在に勝手に戻していない。

forest route も、retained receiver の条件、donor の点数と総点数、
collision budget、実際に得た optimizer partition の one-color capacity を
保持している。非集中需要の場合だけ総供給条件が exact になることも、
依存先 C の十分性・必要性の区別と一致する。

新 normal theorem を新 receiver に転用する際に必要な
\[
F\longmapsto
\bigl(F(u_e,y_i,z_j),F(u_e,y_j,z_i)\bigr)_{e=(i,j)}
\]
の実際の単射性を、像次元から推論していない。
同じ label と edge vector の共有条件、整数 allocation の実行可能性、
dependent marked columns の一般 composition は未証明の義務として
明示されている。これは現在の定理から言える範囲を適切に限定している。
