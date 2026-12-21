# 原G9の照合と残る範囲

原典（Step A/B/Cの主要証拠）: `bc1d81d8fc7d682cf829aa767a37f898dbeffad2`,
`Friedland/Workstreams/RECT-H3/2026-12-15/all-equality-layers/PROOF.md`,
Git blob `735f2994b30befdde4c5e77380739835a9cada57`。G2は
`5da9867da2d853222c20f3de843879d1c4f4e7ac`,
`Friedland/Workstreams/RECT-H3/2026-12-15/star-boundary-routing/PROOF.md` §2。
W.2の一般の両側群条件を満たすと仮定したのではない。

## Step B で供給する実入力
- D 偶数の普通単点受信先は橋なし。半需要 D/2 の個別 bin の元ラベルを読む。
- D 奇数 u=2: s=2 の特別 donor の唯一の最終星を、単点受信先の一組に共有。
- D 奇数 u≥4 偶数: disjoint singleton pair bins に分け、他の bin で丸ごと確保した
  donor の最終星1本を循環して供給。受信先は各々1橋だけ。
- D 奇数 u≥3 奇数: disjoint singleton pair bins と最後の mixed pair。先頭の
  untrimmed donor が最後の mixed pair に回る。特別 donor は丸ごと先頭 bin にあり、
  最後の singleton の ordinary graph に入らない。
- 最終星 (i,k) は両者の ordinary graph と own groups から明示的に外す。
  P の ordinary chart は i、相手 owner β、k の3ラベルを除き、
  特別座標 `x_β,dx,x_k;y_β,y_k` に対応する。Q は転置。
  したがって普通の paired singleton は N=R−1、A=a−1、B=b−1、
  s=N−3=R−4。片側の centroid を二重に追加しない。
- 元各 ordinary 群の一定の chronological flags で元の半星数を読む。
  ここから `2*Σ g8OneWayStarMass(flags)=D−1` と `length(flags)≤t` を
  実際に供給するのが Step B→受理宣言の接続である。
  原 paper の記述を Lean 有限ラベル一致とは数えない。

## 非平坦 singleton 算術
C_t(r) は既存長方形コスト、σ=(C_t(r)−t)/(t(t−1))。
任意の選択 flags を持つ長さ m≤t の実 donor の正規化占有費用は
m + 2 σ e 以上（e は片方向半星数）。`hBook` は実パスがこの既存DP値
以上と証明する。独立の別配置や標準形を仮定しない。
総和は (N−3)+σ(D−1) を払い、欠損として D(1−σ) を後払いできる
（差は 1−σ≥0）。r+2≤2t の費用は既受理 singleton margin 0203 へ。
2t≤r+1 なら各実 donor が flat、総費用は (N−3)+(D−1)。
どちらも同一実 chart の共有橋 `min(4,r+1)` をちょうど一度加える。
r=1 は従来の radial bound、r=0 は零形式。r≥2 の二分岐は境界も網羅。
r=2 の費用を4とせず3とする。hPay を実消費する同一 raw G2 projector と
物理 pullback は別の段階。

## G9 特別受信先の小 t
元 G9 非割切枝は t≥4、q∈[1,t−2]。0245 の special-source 検証は
t≥6 であり、以下を未証明の拡張として分離する（普通 singleton の
t≥2 支払式とは別）。
- t=5 は D=(t−1)(L−t) が常に偶数、したがって mixed 橋失点なし。
  q=1,2,3、実特別 half-demand h=ceil(D_s/2) に対して degree 3/4 の
  原配置が必要。h≥6、w=max(3,q)=3、m=h/3≥2≥h%3、
  各星を別 donor に置く。q=1,2 の余裕は rank2 で
  5(2t+w_0+3)/3≤t²+t w_0、rank3 で
  2t+w_0+3≤(t−1)²+(t−1)w_0、rank4 で
  (2t+w_0+3)/3≤(t−2)²+(t−2)w_0（w_0=L−4t≥0、t=5）。
  q=3 は原 proof の平方完成で 3t(t−4)/4>0。
- t=4,q=1,2 は h=3m+e (e=0,1,2)。m 個の degree3 と、
  e>0 の場合だけ別 donor の degree e。small star を破棄しない。
  rank2 の普通費用は m_0+min(3,d)（d は実星次数、m_0 はその donor
  の元ラベル数）、rank≥3 は m_0+min(2r−1,2d)。
  したがって全体の普通費用率 σ_r は r=2 で 1/2、r=3 で 5/6、
  r≥4 で 1 と下界評価できる（それぞれ 2d に掛ける）。
  A=a−(4−q)≥q+5≥6、B≥A、D_s=q(A+B−q−1)。
  r=2: D_s/2+1≤2B−1≤4(B−2)≤(A−2)(B−2)。
  r=3: D_s/6≤(2B−2)/3≤3(B−3)≤(A−3)(B−3)。
  r≥4: 追加損失0。実径方向数を保持し、混合橋の場合は h=floor(D_s/2)、
  元有向 D_s−1、その最後の1は同じ橋でのみ回収する。
- t=2,3 は元 paper の別証明。可除枝、R≥tc、全 t-owner zero kernel、
  実 original label delivery 等をこの特別費用の成立から導出しない。
