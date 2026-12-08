# Critical budget / scope: 最終 hash 独立レビュー

2026-12-08 JST。担当: literature agent。root の凍結宣言後の対象 hash を確認した。原稿及び repository は変更せず、新しい parameter scan 又は numerical tests は実行していない。

## 固定対象と判定

- 対象: `/workspace/scratch/811277683bbe/critical_bridge_continuation/CRITICAL_BUDGET_SCOPE.md`
- SHA-256: `a768ca62e3253d3457da572446462e1b8b02bc221448cf349a2e5f42abe8645f`
- bytes: 7520。
- 依存する multiple-of-three theorem: SHA-256 `86a473b834d865789252cf0966f9dcc45038aeac59b5df6cd878d94d748fdfdd`、独立レビュー済み。
- retained pair source SHA-256: `2d9e06f3d04fb7999e6c1d5a614fc9262010d8bfd1149b14ddedd17c265db1f5`。原稿の source path に実在し、既レビューの repeated-slope source と同一 bytes。

**判定: sufficient criterion、prescribed counts 内の最適化、fixed-corner obstruction、a=9 の infinite budget-failure family の全てに、数学的な欠落を認めない。** 全 format の解決又は tensor defectivity とは明確に区別されている。

## 1. Ceiling identity と range checks

odd a≥9、m≥a、h=m−1、H=m²−r、σ=r(a+2h)−am² とする。r が ceiling なので 0≤σ<a+2h、また 2hr=aH+σ は厳密な恒等式である。

r≥3m は (a−6)m≥3a−6 から従い、m≥a と a²−9a+6≥0 により確認できる。integer bound m²−2h と critical rational value を比べる差は

\[
2h(m^2-a-2h)\ge0
\]

なので r≤m²−2h、従って ν=ceil(H/h)≥2。r≥m によって H≤mh なので ν≤m。

q=ceil(H/(2h)) については、even m で H≤mh、odd m で r≥2m−1 による H≤h² を用いると q≤floor(m/2)。H≥2h により q≥1。したがって pair theorem の 2≤ν≤m と、triple theorem の n=q≥1、m≥2q は全て満たされる。ν≤r、3q≤r も r≥3m から従う。

## 2. Actual global assembly

p=(a−3)/2 とし、一つの triple に 3q、p 個の pairs に各 ν labels を割り当てる。3q+pν≤r で labels は足りる。outside first-only arms を含めた coranks は

\[
f_3(m,m,3q,r-3q)=[3H-6hq]_+=0,
\]

\[
f_2(m,m,\nu,r-\nu)=[2H-2h\nu]_+=0.
\]

pair source は all-singletons case であり、ν≥2 はその first balance condition、collision cost は零なので第二 balance は自動的に成立する。saturation budget は H≤hν と一致する。

local outside arms は外側の labels の first factors に依存しないため、local nonempty opens は unrestricted actual long factors と各 block 内の supported own first factors の共通 product space へ非空に引き戻される。有限個の minors の積は零多項式ではない。

unused labels の x=0 は polynomial parameterization の derivative witness であり、零 tensor を smooth projective point と扱っていない。そこで残る A⊗y⊗z は正確に actual first derivative arm。nonzero maximal minor を保つ open で first factors を非零にできるので、通常の full tangents による結論へ戻せる。

## 3. G=1 が最適となる範囲

q=ceil(x/2)、ν=ceil(x)、x=H/h に対して δ=2q−ν∈{0,1}。a=3G+2D のとき prescribed own-count cost は

\[
3Gq+D\nu=aq-D\delta.
\]

odd a では G は正の odd integer で、最大 D=(a−3)/2 は G=1 で達成される。δ=1 ではこれが最小 cost、δ=0 では全て同じ cost。従って G=1 は常に最適な一つであり、原稿は唯一性までは主張していない。

この最適性は同じ local counts 3q と ν を採用する decompositions の間だけの結論である。他の marked counts、mixed arms、collision transfer、又は元の tensor rank に対する必要条件ではない。

a|r なら r=aN と書け、H/(2h)=N−σ/(2ha)≤N から q≤N、ν≤2N。従って 3q+pν≤(3+2p)N=aN=r となり、追加された divisible-count corollary も正しい。

## 4. Fixed odd corner の不可能性

odd m の corner count T=3h/2 と、各 pair の独立 saturation lower bound ν≥H/h を用いる。GT+Dν≤r なら

\[
3Gh^2+(a-3G)H\le2hr=aH+\sigma,
\]

従って 3G(r−2m+1)≤σ が必要である。ところが r≥3m、G≥1 により左辺≥3m+3。一方 σ は integer なので σ≤a+2m−3≤3m−3。この矛盾は全ての該当 G,D に適用される。

従って fixed corner と independently saturated pairs だけの assembly は、指定された odd a≥9、m≥a の critical range に一つも allocation を与えない。この結論は corner local theorem の正しさを否定せず、異なる global constructions を否定もしない。

## 5. a=9 の infinite family の exact arithmetic

割り算

\[
\frac{9m^2}{2m+7}=\frac92m-\frac{63}{4}
+\frac{441}{4(2m+7)}
\]

を直接確認した。m≥218 では最後の項が 0 と 1/4 の間にある。

even m=2k≥218 では r=9k−15、H/h=2k−7/2+23/[2(2k−1)]。k≥109 なので最後の項は 0 と 1/2 の間、従って ν=2k−3、q=k−1。prescribed cost は 9k−12=r+3。

odd m=2k+1≥219 では r=9k−11、H/h=2k−5/2+6/k。再び最後の項は 0 と 1/2 の間で、ν=2k−2、q=k−1。cost は 9k−9=r+2。

従って全 m≥218 を二 parity に分けた infinite failure の証明は exact であり、finite scan の外挿ではない。この閾値の最小性は主張していない。また、これらの formats が他の既存結果でも未解決だとは言っていない。

## 6. 最終的な範囲

local theorem は aspect-ratio cap を外すが、整数点数の inequality 3q+pν≤r 自体は残る。原稿はその sufficient consequence、a|r での自動成立、fixed rule の不可能性を別々の論理命題として扱っている。全 Friedland 予想の解決・全 critical formats への十分性・失敗時の defectivity をいずれも主張していない。
