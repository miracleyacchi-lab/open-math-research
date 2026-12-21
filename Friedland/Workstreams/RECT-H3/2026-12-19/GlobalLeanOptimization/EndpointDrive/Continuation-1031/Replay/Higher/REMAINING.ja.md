# HIGHER 10:31: sqrt/no-discount を静的 Formula 4 で閉じる最短経路

## 今回よくなった出口

sqrt の本体では E<c なので真正 Z=P。さらに「動く支持の次元を引く」
必要もない。既合格の真正 proper-support Formula 4 は
\(ku<Q(1/\alpha+u)\) を与える。ここで \(u=(E-L)/L\), \(Q=1+u\),
\(\alpha=1-L/c\), \(k=\lceil2\sqrt b\rceil\)。
新定理 `higher_sqrt_static_formula4_excluded1031` は逆向き不等式
\(Q(1/\alpha+u)\le ku\) を同じ範囲で供給する。具体的に、
\(u<1/4\)、\(c>11L\)、\(1/u\le 3k/4\) なので
\[
Q(1/\alpha+u)/u=1+u+1/\alpha+(1/\alpha)(1/u)
\le 2.35+0.825k\le k,\quad k\ge14.
\]
最後の \(k\ge14\) も \(b\ge65,4b\le k^2,k\ge0\) から証明。
新定理は厳格6.024秒・独立3.413秒、標準3公理のみ。
したがってこの最初の分枝では \(dZ\)、\(dP\) の運動量課金、
非自明な支持座標出力 \(h_{\rm velocity}\)/\(h_F\) は**消える**。
真静的旗の存在・記録支配性・静的次元上界は依然必要。

## 紙面・既合格と未供給条件の境界

- 既合格 `actual_case3a_defect_of_no_grid`
  (`SharedSpineActualCase3aDefect.lean:30`) は定理名によらず次元一般。
  同じ原座標/半径商の \(\nu>0\) と \(\nu+\operatorname{rank}A=c E\)
  を、\(\neg\mathrm{GridSpan}\) と商次元 \(E\) から供給する。
- 既合格 `actual_contact_coefficient_same_zero_chart`
  (`SharedSpineActualContactCoefficientSamePoint.lean:10`) は、原Nの最大
  rank・同一zero-chartその他を受け、真正接触の次元等式を同じ M で返す。
- 既合格 `actual_case3a_formula4_at_native_point`
  (`SharedSpineCase3aFormula4AtNativePoint.lean:14`) は記号 a,b,c,r の一般型。
  proper 支持、同じ原Nの局所支持rank w、その最大性、全outsideで同じ kept
  columns の非零minor、実Jと実接線次元、静的 Schubert を要求する。
  その内部で `hcontact` と `hlower` を実際の native M に繋いでいる。
  これと新静的 scalar 定理は矛盾に直結する（検証済みの不等式を再実行しない）。
- `actual_case3a_literal_witnesses` は一般の \(c<r\) 条件下で、
  真の最大rankと最大conormal層を保つ元の chart から w、kept set、および
  各outside minorの実証人を構成する。異なる局所証人は固定の共通chartと
  多項式積へ転送する。今回の厳格域では \(ab>L+c\) から \(r=R>c\)。
  この層を導く原多項式 chart の再利用が必要であり、
  個々の局所証人を同一点とは宣言しない。
- `higher_genuine_pair_quotient_guard1031` は補助候補。原ラベル s の
  座標radialと、\(r-1\le(a-1)(b-1)\) 個の off-row/off-column 座標radial
  を用い、原対二腕と半径行の \(r+L\) minor を単位行列にする。
  既合格 `actual_all_pair_dimensions_guard`
  (`SharedSpineActualAllPairRankGuard.lean:10`) が全ラベルの \(L\)-次元接線
  と商次元 \(ab-r\) の一つの真正raw openを出す。
  初回 strict 4.132秒は局所展開・simp・商の型揃えで失敗、修正後は未再検証。
  受理済みと数えない。

## 残る本当の実記録支配性 hU

\(\mathcal D\) は k 個の選択ラベルの行/列の和から選択対角を除いた物理セル。
その記録空間 \(\mathcal R=\operatorname{Hom}(\mathcal D,W)\) は
\(nE\) 次元で \(n=k(a+b-k-1)\)。原稿 HIGHER §3 の sqrt では
\(t=0, B=b-k, h=3, p_0=2k-3\)。

1. 第一、第二の私有 B-plane を任意の一般直和 \(V_1,V_2\) とし、
   \(W=V_1\oplus V_2\oplus D_0\)。第三以降の一般 B-plane \(U_i\) が
   \(D_0\) に onto なら、固定された一つの \(P_0:Y_0\twoheadrightarrow D_0\)
   を満たす写像 \(Y_0\simeq U_i\) が存在する。証明は
   \(\ker P_0\) と \(\ker (U_i\to D_0)\) の等次元同型と、二つの右逆を
   同じ出力 \(D_0\) 上で合わせる。第三行では \(\ker P_0\) の両投影が
   単射な一般open（座標埋込みの証人を使える）。最初の2行をそれに合わせる。
   後続では実際の2段の一ブロック差分が、同じ端点表で単純スペクトルに
   なる非零条件を交差。一般 B-plane のパラメータ化と各ブロックの
   真正核生成が同じコアを読む必要がある。
2. 同じ選択対角・同じ spare roster に `higher_zero_scalar_for_join` の
   物理基底を使用。元の独立slotの容量を Fin へ運び、共通 \(\lambda\) と
   3つのowner slot の補正を `higher_t0_same_quotient_kernel_basis` に入れる。
   既合格の一つの非零小行列と負荷読戻しは局所的供給。
   支配性には任意の記録多項式 \(p(F,C)\ne0\) を考え、
   まず \(C\) の係数が非零となる一般 \(F\) を選び、同じ \(F\) で既合格の
   任意負荷に対する polynomial-density を使う（または記録＋群の支配を直接）。
   その一つの \(F,C\) で全 \(r=ab-E\) 個の真正純積核基底を組み直す。
3. 許容ゲージは共通商座標と選択private行の基底変換。
   \(Y_s\) は恒等として各交差セルと各個別接線の像を保つ。
   真正な原順序付き独立radial locusから比較記録までの支配を示した後、
   原変数側で最大normal・同一radical rank・全原対guardに制限する。
   原rank・核chartの非零条件は対応する正常wordの自由変数での非零多項式。
   base に戻す際は free-normal 変数の非零係数を一つ選んだ非零openを採る。
   特定ガード多項式の非零値がゲージに不変とは仮定しない。
   真正な rank 性質と共有セルの構造をゲージで運ぶ。

## 残る静的 hSchubert（非自明な hF なし）

固定真正 \(P\)（次元 p）と \(F_i=P\cap K_i\)（次元 s）では
全ペアguardにより \(F_i\cap F_j=0\)。
既合格 `higher_actual_retained_record_charge0959` は同じ物理セルの
rank-nullity。単独セルに s、共有セルに \(2s\) が掛かり、
合計
\[
 (n-k(k-1))s+2k(k-1)s=kLs.
\]
ここから動く旗を含めるが、支持の速度は使わない：
- 各固定 P は有限個の通常の Grassmann pivot で \(pH\) パラメータ。
  各 \(F_i\subset P\) はその上の graph pivot で \(s(p-s)=sw\)。
- 同一の保持セルの線型試験に実際の \(kLs\) rank pivot を選ぶ。
  各旗chartにさらに有限個のpivotで分け、
  残りの \(nE-kLs\) 記録係数で全セルを分数式として解く。
  よってchartパラメータ総数は \(nE-kLs+pH+ksw\) 以下。
- `finite_fibre_chart_bound88` を \(A\) =物理記録座標、
  \(B\) =空型（支持座標を出力しない）として消費する。
  各真正な元記録で旗が一つ存在すれば、空型への写像はただ一つで
  `hF` の polynomial density は自明。必要な非自明入力は上記の hU と
  同じ真正記録の有限旗chart被覆。その結果 \(nE\le nE-kLs+pH+ksw\)、
  すなわち \(k(L-w)s=k(m+j)s\le pH\)。
- これを元の Contact/Gale の同一最大normal点に適用して Formula 4、
  新しい静的scalar拒否定理、元の `GridSpan` 橋の順に消費。
  現時点でその出口・公式根への統合は未達。提出・pushなし。

原稿の固定場所は先行 `HIGHER-ProperBranch-And-ActualJet-1015.ja.md` の
pinned table を継承。追加参照：`FULL_MULTIBATCH.md` §4（proper uncharged
bound の原実装入口）と `EFFECTIVE_OUTER.md:25–35`、`HIGHER.md:77–116,136`。
