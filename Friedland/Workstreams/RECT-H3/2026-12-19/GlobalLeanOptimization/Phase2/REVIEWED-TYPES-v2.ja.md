# 追加照合した主な宣言と固定ソース

固定版 d367950139538e540e52769a5f49dd9bf3ef0db7。K は終了等の結果を記録した独立再生、K* は独立ログと別の使用記録等を併読すべきもの、L は frontend まで。ソースへのリンクは型クラス・変数宣言も含む。今回の新規 Lean 検証ではない。

## WideFinal29 (K)
[source](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave30/Results/Wide/frozen29-bands/WideFinal29.lean) blob `95d4bfeab2efc5fbea40f2739471d17c6b66810f`, SHA256 `97addf1e8d6e9e47756124c2ba2424bafe872335af686d852850c253c73d0c59`

[log](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave31/Results/Wide/frozen29-replay/WideFinal29.kernel.log), SHA256 `beff34d0126cf3b0d634387e86e87027161510399f74af5f49a7e06b6d97659e`

```lean
theorem integral_middle (h : Strict a b c) (he : b ∣ expected a b c) :
    GridSpan a b c (expected a b c)
```

## WideBackFinal30 (K)
[source](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave31/Results/Wide/frozen30-back/WideBackFinal30.lean) blob `346c0c86048859e4ca1b0ea2dc650a45ba97e618`, SHA256 `ff42178e229bcb5798ebff33173816f356d16de0e142018c8b4a99fe73993bfd`

[log](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave31/Results/Wide/frozen30-replay/WideBackFinal30.kernel.log), SHA256 `59cb64846d9e963366ba19e93f9fd9c767f2ae96ab81d34ea8cf30eb06f27d1f`

```lean
theorem integral_third (h : Strict a b c) (he : c ∣ expected a b c) :
    GridSpan a b c (expected a b c)
```

## WideAllRates36 (K)
[source](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave36/Final/Wide/frozen36-allrates/WideAllRates36.lean) blob `99d3ba985b82415e52bc19142d3934f143a731e1`, SHA256 `ae468fcde6333d0f85a45cb5942c57ca44e7bde7fd3c0d61150cd0853297598c`

[log](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave36/Final/Wide/frozen36-allrates/terminal.kernel.log), SHA256 `6113523dd1726bf6c841035a2c5184f89b02d79522f7b4eacd767f06cda46a28`

```lean
theorem arbitrary_rate (H : Strict a b c) (hq : 0<q)
    (hcop : Nat.Coprime q p) (ha : 2*q*p+2≤a)
    (hr : q*expected a b c=p*c) :
    GridSpan a b c (expected a b c)
```

```lean
theorem all_rates (H : Strict a b c) (hq : 2≤q) (hs : 1≤s)
    (hcop : Nat.Coprime q s) (ha : 2*q*s+2≤a) (hb : 2*q*(q+s)≤b)
    (hr : q*expected a b c=(q+s)*c) :
    GridSpan a b c (expected a b c)
```

```lean
theorem rate_progression (H : Strict a b c) (hq : 2≤q) (hs : 1≤s)
    (he : q≤e) (ha : a=e*s+2+q*k) (hb : e*(q+s)≤b) (hc : q∣c)
    (hr : q*expected a b c=(q+s)*c) :
    GridSpan a b c (expected a b c)
```

## WideCriticalRates36 (K)
[source](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave36/Final/Wide/frozen36-canonical/WideCriticalRates36.lean) blob `1f0be4967316a9a83e765b231781024576783fc3`, SHA256 `8f9e02ae762076b1c65c18a986e9f867bda42e274817500c727aa7e31824b3a6`

[log](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave36/Final/Wide/frozen36-replayE/critical36.kernel.log), SHA256 `0e855e6935067b616ed6f077c53289d53d3678fddc2dc14d80f27bbc5425bae3`

```lean
theorem canonical_cutoff (H : Strict a b c)
    (ha : (rateDen a b c+1)*rateExcess a b c+2≤a)
    (hb : (rateDen a b c+1)*(rateDen a b c+1)≤b) :
    GridSpan a b c (expected a b c)
```

```lean
theorem window_grid (H : Strict a b c) (ha : 13≤a) (hb : 2*a≤b)
    (h : rateWindow a b (rateDen a b c) (rateExcess a b c)) :
    GridSpan a b c (expected a b c)
```

## WideHighRates36 (K)
[source](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave36/Final/Wide/frozen36-highrates/WideHighRates36.lean) blob `33431f2374828d35870a7964cc494693bc98da2b`, SHA256 `ecdd1f74c7c3bb7dc25073e2d011fcc3d60c9ca7f941fdecaff383a91472f484`

[log](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave36/Final/Wide/frozen36-replayD/highterminal.kernel.log), SHA256 `0a29c94b5f9c5305340ae40cd555764550ca8f0b97784dd5f7257b5c81ff3b5b`

```lean
theorem high_rates (H : Strict a b c) (hq : 4≤q) (hs : q≤s)
    (hcop : Nat.Coprime q s) (ha : q*s+2≤a) (hr : q*expected a b c=(q+s)*c) :
    GridSpan a b c (expected a b c)
```

## BoundaryPlateau (K)
[source](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-LeanRound127/Axes/BoundaryPlateau.lean) blob `d88eb6468804c720e83d6d1ec074e95eb45d7cc9`, SHA256 `9ec3c2196255a51b14aad00e1d1c8fe6dee7712e921b523422ae085274bcf583`

[log](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-LeanRound127/Axes/BoundaryPlateau.kernel.log), SHA256 `29da90d5687926ec1c5944e78172d88aae9018279e9dfa11e78c845310cf4259`

```lean
theorem strict_terminal_grid (h : Strict a b c) (hE : deficit a b c ≤ L a b) :
    GridSpan a b c (expected a b c)
```

```lean
theorem exact_iff_off_terminal : H3Exact ↔
    ∀ a b c : ℕ, Strict a b c → L a b < deficit a b c →
      GridSpan a b c (expected a b c)
```

## LowDeficitLift127 (K*)
[source](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-LeanRound127/LowDeficit/LowDeficitLift127.lean) blob `525f1344b9221e9347c64d16fd2201381e11bbb4`, SHA256 `4b7905a33a857472638aa5b42d6dc868eb116a6c8b0f2e0713fc217c2d7d0e0b`

[log](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-LeanRound127/LowDeficit/LowDeficitLift127.kernel.log), SHA256 `57b7ba7b328380a2d3913ae711f34db2589e4cb24a7c902986efa2d08c7cb7d6`

```lean
theorem actual_grid_through_penultimate {a b c : Nat} (h : Strict a b c)
    (hE : deficit a b c ≤ L a b + 1) :
    GridSpan a b c (expected a b c)
```

## ThirdThinRemainder109 (K*)
[source](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave109/ThinRemainder/src/ThirdThinRemainder109.lean) blob `bebf1a7fcf6942ac729c3a25a35186723e4da8e7`, SHA256 `caa6f48f4118e0d7897e8b71a622bbe3dc0837632f3838d8075379417f6aad5b`

[log](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave109/ThinRemainder/logs/ThirdThinRemainder109.kernel.log), SHA256 `27171dbec509a7786564dcf48548222121f7adc1f6131b69801c6036e363cbd1`

```lean
theorem third_gap_thin_remainder_grid109 {a b s : ℕ}
    (h : ThirdThin107 a b s)
    (hres : leftoverOwners109 a b*(a+b-2) ≤ thirdSurplus109 a b) :
    GridSpan a b (a+b+1) (expected a b (a+b+1))
```

## FlagBand34 (K)
[source](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave36/Final/Large/flag-band/FlagBand34.lean) blob `bf076e95d6ba0b9770173010eff65845ab1a70b5`, SHA256 `f1e4f9978072df0ba59f18394d7da513105349446bc76ad028b9fe051afa8dbc`

[log](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave36/Final/Large/flag-band-replay/FlagBand34-replay.log), SHA256 `1ea4ee87b025a182cc602ee921daa04116bc6cb8779c424e55d5d75d5a56cace`

```lean
theorem strip_grid34 (hs : Strict a b c) (hb : 6*a ≤ b)
    (hl : 3*L a b ≤ c) (hd : 5*L a b ≤ (deficit a b c / L a b+1)*(deficit a b c / L a b+1)) :
    GridSpan a b c (expected a b c)
```

```lean
theorem ratio_grid34 (hs : Strict a b c) (hb : 6*a ≤ b)
    (hsz : 2000*L a b ≤ a*a) (hl : 3*L a b ≤ c) (hu : c ≤ 8*L a b) :
    GridSpan a b c (expected a b c)
```

## PencilGrid39 (K)
[source](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave39/LongPencil/pencil-grid/PencilGrid39.lean) blob `22d669a2abbe62ed6cadf895ccc468cfad0bef0a`, SHA256 `568057b0cc80401a3168205f83106a715d7f1fe48a68ea0d2f724bde7e6d0810`

[log](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave39/LongPencil/pencil-grid-replay/PencilGrid39-replay.log), SHA256 `b1bac25439b9f9ed818f4b7fa082c20fc32966f034dd2b2709d80e5c62ae0a3d`

```lean
theorem pencil_grid39 (hs : Strict a b c) (hk : 17≤K)
    (hlo : (K-1)*L a b < deficit a b c)
    (he : deficit a b c+B=K*(L a b+1-K))
    (hQ : 3*L a b*L a b ≤ (c-L a b)*(K*K))
    (hB : 20*B*L a b ≤ a*(K*K)) :
    GridSpan a b c (expected a b c)
```

## MixedTerminal40 (K)
[source](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave42/Long/mixed-delta40/Sources/MixedTerminal40.lean) blob `e382dc8fac6cc0220afda22b3b66ad4f5ffcba7d`, SHA256 `b7bfdc6422cd9990d727a8b66b169a23692496e3ac1fe5d5c84f3ce03dc199dc`

[log](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave42/Long/mixed-delta40/Logs/MixedTerminal40-replay.log), SHA256 `15167a239b88ebcc4435b90d2afa030ba665f4856ee19349ec82dc47bcb378e1`

```lean
theorem balanced_grid40 (hs : Strict a b c) (hq : 800≤q)
    (ha : 1000*q≤a) (hb : b≤2*a)
    (hlo : q*L a b ≤ deficit a b c) (hneg : deficit a b c ≤ (q+1)*(L a b+1-(q+1))) :
    GridSpan a b c (expected a b c)
```

```lean
theorem tall_layers40 (hs : Strict a b c) (hq : 3000≤q) (hb : b≤2*a)
    (hlo : q*L a b ≤ deficit a b c) (hneg : deficit a b c ≤ (q+1)*(L a b+1-(q+1))) :
    GridSpan a b c (expected a b c)
```

## CenteredPairedCounts151 (K*)
[source](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave110/CenteredExactPairGuards/CenteredPairedCounts151.lean) blob `085d98f0022a8b35f8624eb2afd6b28843dba814`, SHA256 `d1632b59355a89a02530806444c8c6cd951f8672a298cec3cf19d828ac3e0021`

[log](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave110/CenteredExactPairGuards/logs/CenteredPairedCounts151.kernel.log), SHA256 `ddae284c184083f91dedb37804aeae80dcd511ac6a9d276401d26c733215208f`

```lean
theorem grid_of_paired_counts (B : ∀ g, Bank C g c) (P : ∀ g, PairBook (B g))
    (cap : ∀ g k, (P g).primaryLoad k + (P g).secondaryLoad k ≤ (B g).k)
    (demand : ∀ g,
      (B g).e * (B g).k - Fintype.card (SlotMap.Label (B g)) ≤ (P g).map.delivered) :
    GridSpan a b c r
```

## CenteredBudget149 (K*)
[source](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave110/CenteredExactPairGuards/CenteredBudget149.lean) blob `143a472fd42a423ce1be1cb043e4761deecb5cf3`, SHA256 `88a223c30f6c9efbd1f820b233731fdcbecaf8b7d12235a1bc291cceccdf71ee`

[log](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave110/CenteredExactPairGuards/logs/CenteredBudget149.kernel.log), SHA256 `f38572e17037ce0db1032575618af79f35de8aff1d2c7afd7559dabdd37fe68d`

```lean
theorem grid_of_unguarded_paper_budgets {a b c r : ℕ} {C : Round b r a}
    (B : ∀ g, Bank C g c) (V : ∀ g, SlotMap (B g))
    (empty : ∀ g, (V g).EmptyFree) (reserved : ∀ g, (V g).AllReserved)
    (cap : ∀ g k, (V g).load k ≤ (B g).k)
    (demand : ∀ g, (B g).e * (B g).k - Fintype.card (Label (B g)) ≤ (V g).delivered) :
    GridSpan a b c r
```

## CenteredAcceptedPlan (K*)
[source](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-18/PaperProofFromH3-EndpointCertificate/Checked/CenteredAcceptedPlan.lean) blob `1880dd8c17733089c2bede9a203195ad6a5265a1`, SHA256 `c21a49ead0fe409dc75ad39c8ae22fd32a0d6b11d2ac19075686d1cccff3d522`

[log](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-18/PaperProofFromH3-EndpointCertificate/Checked/CenteredAcceptedPlan.kernel.log), SHA256 `3ea617d05f1f6fc71ada9d747b578c5415e195c3c041bad58fbc088df9f090ff`

```lean
theorem grid_of_acceptance (D : Plan a b r) (B : ∀ g, Bank D.round g c)
    (P : ∀ g, Bank.PairBook (B g))
    (cap : ∀ g t, t ≤ (B g).k+1 →
      paddedCount (B g).e ((P g).primaryWeight
        (D.paint ((B g).idx (P g).primary.succ))) t +
      paddedCount (B g).e ((P g).secondaryWeight
        (D.paint ((B g).idx (P g).secondary.succ))) ((B g).k+1-t) ≤ (B g).e)
    (demand : ∀ g, (B g).e * (B g).k - Fintype.card (Bank.SlotMap.Label (B g)) ≤ (P g).map.delivered) :
    GridSpan a b c r
```

## UniformGlobal (L)
[source](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave9/Geometry/UniformGlobal.lean) blob `a7560f170d2baedb6930c9511b84ca438cfba020`, SHA256 `6e06bd688fde12b13f5d7faaad94d9ee1488a66c6f4675f27013fa78a731e46d`

[log](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave9/Geometry/UniformGlobal.log), SHA256 `9fcdabe1f52aeafd2b7f89aa0faa8f791add7cf52570dffcde0d26e4f0953377`

```lean
theorem long_of_either_divides {a b c : ℕ} (h : Strict a b c)
    (hl : L a b≤c) (hD : a∣expected a b c ∨ b∣expected a b c) :
    GridSpan a b c (expected a b c)
```

## WideAllThird35 (L)
[source](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave35/Late/Wide/frozen35-all/WideAllThird35.lean) blob `d6538010554e45b545fe31361744021e5ed52f8f`, SHA256 `d96c02cfff61a3f3d73d4270848853c0762063308e4b4bcc9a69a03085161957`

[log](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave35/Late/Wide/frozen35-all/WideAllThird35.log), SHA256 `b13080f97d45470badfeed1087d5319c4b409c36022127932aa7b00182397b5a`

```lean
theorem denominator_le_four (H : Strict a b c) (hq : 1≤q) (hu : q≤4)
    (hd : c∣q*expected a b c) : GridSpan a b c (expected a b c)
```

## PencilWideBudget (K*)
[source](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave20/Low/WidePencil/PencilWideBudget.lean) blob `343d894fa6ba01585e31a6e50432bc89c5b22ddf`, SHA256 `4160ef31b79621c9d1d5ee5a1b21ffacf2645f99e224b2bb5f838e4942032df6`

[log](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave20/Low/WidePencil/PencilWideBudget.kernel.log), SHA256 `9200d3bdc6bfe88a9e27e8b9ded59835fc852749fc772ca42e50e883df886494`

```lean
theorem grid_budget {a b n r t : ℕ} (hn : 0<n) (ht : 3≤t) (ha : t≤a) (hab : a≤b)
    (hmark : n*t≤r) (hB : 2*(a*b)≤2*r+t*L a b) :
    GridSpan a b (2*n) r
```
