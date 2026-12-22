# 07:11第2作業：early/large-first残存の幅削減
正準 P35 の全称early葉に対し、旧 P22/P24/P26 の受理済み幾何から以下が論理的に帰結する。ただし現P35名付きconsumerのLean受理は別途必要。
- `early_short_residual0058` は a≥8,b≥14,1≤t≤3 の全幅で非零丸め補正を強制。Δ=4−(4⌈a(2b+t)/4⌉−a(2b+t))≥1。よって 2b≤D≤a*t*(2a−4+t)≤6a²、b≤3a²。P35EarlyWidth0711 は正準ScopeとCapを保持する実葉同値を目標とし、単一dispatcher待ち。
- `early_four_even_p24_bound0143` は a≥8、t=4、aまたはb偶数なら b≤a²−a。P24旧受理済み、P35接続未実施。
- `outer_positive_through_four_p26_0225` は25≤a≤47,400a≤b,L<c≤L+4を一括排除済み。旧命題の実証拠を固定し、P35ならc≤Lとなる名付きconsumer候補 P35OuterEarlyPending0711 は依存追加21件約8MBの資源観点から未起動。薄型証明実現後に必要なら検証、旧証明再走禁止。
- `odd_lower_p26_width0225` はc=L、a=2h+1,b=2m+1,h≥3でm+1<h(h−1)。両偶でない条件は `early_boundary_p24_both_odd0225`。旧受理済み、現P35 exact接続未実施。
- t4両奇大aは旧 `OuterOddT4.Shape` がh≤23に限った有限証明だった。実Y,D,w,Qは任意hで定義可能なので、新しい記号的証明を準備。条件: h≥12,m≥100h のPureNumericRoster1858全条件、追加2*(A h*A h)≤2m+1で正確expected=A h*m+3h+2（a=2h+1,b=2m+1,c=L+4）。a≥49の奇数なら幅b≥2a²がm≥100hを含意するため、旧pureNumericRosterHit1858で切られる。成功時は新規cutではないが、従来未確認だった無限域の実Scope空性を得る。
- 外部check_arith.pyはh=12..999の3952新規サンプル全整数条件を確認。Lean受理でも任意h証明でもない。新規一般化の確認用であり個別証明を量産しない。
- 旧Grouped、SIX_ONE等は再計算しない。正準根との合成がOOMなら旧hit実証拠と資源障害を分離する。

## 07:37時点の作業状態
P35EarlyWidth0711、OuterOddT4ShapeGeneric0711、OuterOddT4GenericRoster0711、OuterOddT4WideHit0711、P35OddFourthWidth0711 はソース作成・単一dispatcher登録済みだが未起動。Shape→Roster→WideHit→P35OddFourthWidthの順で依存receiptを要求。P35OuterEarlyPending0711 は資源上の理由で未登録。E95集合縮約の事業優先に従い、これらの検証は依存待ち／優先待ち。新規領域受理数・公式切断増分は0。
