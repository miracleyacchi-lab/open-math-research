# SHARED_SPINE §2: a ≥ 13 の半幅側

固定紙面は `h3-lowdeficit-bundle/SHARED_SPINE.md`。元の定義
`n=a−2, L=b+n, f=E−L, d=f+n, α=1−L/c` を変えない。

- この算術出口の条件は **b≥2d, f≥10**。a≥13 なら n≥11、
  b≥2(f+n)≥42、d+n≤2d なので式(5)の t≥1。元の厳密な
  丸めより c/L>a/(1+δ+1/b)−1≥13/(3/2+1/42)−1 なので α>.838。
  f/L≤1 は f≤d≤b/2≤L/2 から出る。
- 一様 t 各組: n*t+d*t≤b は t≤⌊b/(d+n)⌋、また
  n*t+d+f*t=(t+1)d≤b は t≤⌊b/d⌋−1 から出る。
  k₂=b−max((t+1)d,d+f(t+1))>nt の場合、t の最大性より
  k₂<n(t+1)。よって k₂−nt 組だけ t+1 とし、同じ上限を満たす。
- 元の k=max(nt,k₂) は C=max((t+1)(f+2n),(t+2)(f+n)),
  L=b+n に対して k=max(nt,L−C+nt)。整数差を有理数に移す際、
  b<max(...) のとき Nat.sub は0だが、外側の max(nt,...) が同じ
  値になるので一致する。これは紙面からの算術照合で、現版には
  Nat floor/cast 供給定理はまだない。
- `charge_reduce_to_knee` は L≤C または C≤L の両方で式(4)→(6)。
  `half_width_knee_contradiction` は C₀=max(2(f+20),3(f+10)),
  C₀≤C, 10C≤nt C₀ から (n,t) を (10,1) に落とし、
  10/60≤f/C₀≤1 から f=10 の単一隅へ落とす。
  `half_width_no_charge` は元の非クリア式(4)の形から直接矛盾。
- 17組/977件の既存有限閉包を、この高次半幅枝では呼ばない。
  f≤9 は別の既存閉包。b<2d の枝は未対象。実接触記録から式(4)を
  供給する幾何・公式 GridSpan は、この算術の結論に含まれない。
