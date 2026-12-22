# 06:15 継続・smallDeficit（2026-12-23 06:50 JST）

## 新規無条件成果（厳格Lean・公理監査・独立カーネル受理）

```lean
RectangularH3.StarBlocks0338.gap_even_star_grid {n : ℕ} :
  GridSpan 5 (10+n*2) (12+n*2) (24+n*5)
RectangularH3.StarBlocks0338.gap_two_even_grid0615 {m : ℕ} (hm : 5≤m) :
  GridSpan 5 (2*m) (2*m+2) (expected 5 (2*m) (2*m+2))
RectangularH3.Backwards107.valid_five_gap_two_even0615 :
  Valid fiveGapTwoEvenHit0615
-- fiveGapTwoEvenHit0615 (a b c : ℕ) :=
--   ∃ m : ℕ, 5≤m ∧ a=5 ∧ b=2*m ∧ c=2*m+2
```

最初の実P33生存・rank top:
```lean
RectangularH3.Backwards107.five_12_14_p33_live0615 :
  Strict 5 12 14 ∧ expected 5 12 14=29 ∧
  14=smallRankHigh0225 5 12 29 ∧
  scopeAfterGapTwoOdd0534 5 12 14 ∧ Cap scopeAfterGapTwoOdd0534 5 12 14
```
実例 (5,12,14;29) はP33の全祖先受理条件と祖先Capを確認済み。P34以降への所属・最新根cutはroot担当であり、ここでは公式cutを二重計上しない。

算術: `RectangularH3.expected_five_gap_two_even0615 {m : ℕ} (hm : 5≤m) : expected 5 (2*m) (2*m+2)=5*m-1`。m=5+n、固定コア (5,10,12;24) と各2×2葉に5標点を足す星型を元物理支持に組み立てる。コアと新葉の大域支持に同一の `gap_evenP` を使用。既合格 `grid_of_star_seeds`, `actual_cross_seed 10 12 24` 消費。別の配置を仮定して貼り合わせず、既合格共通非零開構成から任意nに移送。

### 証明書と論理健全性
- seed0、mod 5、core 実行列 600×648 と local projected 実行列 240×899。全 raw/packed 一致648+899件、全積行600+240件。いずれも strict/audit/K 受理。
- TreeWide の各 leaf で widenWordを一度照合、fork の同一添字評価への健全性を `treeWideOK_pack0615` で証明。数値データだけに依存しない。
- 旧24標点は新supportで各YまたはZ零、各旧寄与≤112、新5寄与≤336、全digit≤4368<8192。 `local_digit_bound_twenty_nine0615`, `gap_even_local_digit_bound` から `complex_surj_proj_sparse_bound0615` の実整数行列をmod5全射→複素数全射へ移送。
- `GapEvenCore.complex_witness`, `GapEvenLocal.complex_witness` は独立にカーネル受理。元の印・物理行列・local row/col等価を readback し `gap_even_core_seed`, `gap_even_local_seed` の同一 `gap_evenP` で組み立て。外部probeは入力再現のみ。
- core (5,4,6;9),(5,6,8;14),(5,8,10;19) はそれぞれ117<120,238<240,399<400 の次元不足。m≥5 の今回の構成に限る。既合格奇側gap2および底辺は再走しない。
- 元のgap2偶側はrank topの実残存例から開始、無条件GridSpanとValidまで成立。これを他の未飽和側の全域解決と呼ばない。

### 最終受理識別子
- StarGapEvenExit0615.lean SHA256 922d9d60405bf59ccd3a3063f80a51802f789405a004271471758b6e6fe30d7c
- StarGapEvenExit0615.olean SHA256 350ca223a202d6d0535c5630c8374b084674453708be340446d8850a423d812c
- Exit strict=2.433s/RSS2,601,380KiB、audit=2.139s/RSS2,569,184KiB、K=5.477s/RSS2,272,920KiB。hold=10.202s。
- FiveGapTwoEvenValid0615.lean SHA256 bb6284210ac9616631639b3544ea2d3828085e0b30450d67cb56544e3c753f88
- FiveGapTwoEvenValid0615.olean SHA256 d679dab1b857d829f7cb74823b57224c6afda452ca5a7f4160c9aa9713a4bf38
- Valid strict=2.668s/RSS2,805,068KiB、audit=2.510s/RSS2,783,356KiB、K=6.432s/RSS2,478,440KiB、hold=11.815s。許容3公理のみ。
- 最大実証明書strict RSS=3,320,592KiB（core rows17、7.475s）、32行区分は全19区分の600行を無再検証で受理。

### 次のa=5候補
- gap3 の算術 `expected_five_gap_three_even0615`, `expected_five_gap_three_odd0615` はstrict/audit/K受理。余剰実装として保存。
- gap3 の既存 Spare／OddPencil Hit 適用候補 `FiveGapThreeHits0615` は厳格型失敗で未受理。残差は m*5+3≤5*m+3 の可換性。再開時にだけ確認し `omega` 等で補完し、正準Scopeの祖先で既除外か実際に確認する。今回はroot停止指示により新規ticketなし。数値・算術・Hit候補・公式除外を分離。
- なお真の残りsmallDeficit全域は最新根から再分類が必要であり、今回の偶gap2全幅は他の族の完了を保証しない。

75新規受理（P33生存10、偶gap2の実構成およびValid、gap3算術を含む）。accepted eventの共有保持時間和1078.911s、外部ロック待機0.408s。queue待機は同時並行のイベント和であり壁時計と混同しない。新規GridSpanは上記一族、公式cut消費はrootが担当。実行環境、M3350、strict/audit22s、K17s、共通dispatcherと4450000KiB床を維持した。失敗TreeWide初版はFailed/、gap3失敗はPending/に保存。METRICS.tsv、LANE-EVENTS.jsonl、Receipts/、Pending/、Tickets/、DIRECT-DEPENDENCIES.tsv、決定論的probe/generator、raw npzを保存。
