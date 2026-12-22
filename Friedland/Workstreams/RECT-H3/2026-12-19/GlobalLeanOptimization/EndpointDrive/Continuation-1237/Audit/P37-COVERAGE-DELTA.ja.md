# P37残存13枝：1207基準からの差分監査

最終公式命題へ渡すのは P37 の `Ends scopeAfterG29D2425660203`。
`official_after_g29_and_d2_42566_0203` を介し H3Exact を得る。
P38 は今回の監査の既受理起点としない。以下は原ソース読取りによる
監査であり、新しいLean受理票ではない。

## 正確な量化とCap

元実装 `ThirdOfficialAfterRestored387Ends.lean`：
`Cap P a b c := c+1<Upper a b → P a b (c+1) → expected a b (c+1) ≠ expected a b c`。
`Ends P := ∀ a b c, Strict a b c → P a b c → Cap P a b c → GridSpan a b c (expected a b c)`。
`afterHit P hit a b c := P a b c ∧ Cap P a b c ∧ ¬hit a b c`。
`Valid hit := ∀ {a b c}, Strict a b c → hit a b c → GridSpan a b c (expected a b c)`。
`Cap`の論理で P は現在点でなく **後続 c+1** に現れる。

Q=afterHit P hit の場合、Q a b c から Cap Q a b c が従う。
Q a b (c+1) の .1 と Q a b c の .2.1 を使う。
したがって各 afterHit 段で新たな端点が突如出現するわけではなく、
Strict∧Q∧Cap Q ↔ Strict∧P∧Cap P∧¬hit。特にP37は外側が
afterHitなので、`Strict∧P37∧Cap P37`と`Strict∧P37`は同じ入力点を表す。
ただし`P37`の内側Capを捨てたり、公式のEnds型を変更してよいという意味ではない。

## 確実に比較できる本物の残存点と証人

`p37_second_remaining_0203` の右→左により (4,27,72) は
Strict∧P37∧Cap P37∧E=L+2 の実在点。L=29,R=77,E=31。
旧13枝では firstAxes、V24定理9.4では a=4→8.1/6.15。中央X.2は
a≥25 なのでこの点を覆わない。今回の純広幅G9の入口（t≥6および
E=t(L−t+1)）にも入らない。t=1または29なら29、2≤t≤28なら
積は56以上。ここでは原G9配分の t≤L の範囲だけを比較した。従って少なくとも中央X.2と今回の
G9枝はP37の全点を覆わない。これはP38が受理された後の残存点の
存在までは示さない。

一方この点の幾何は既受理
`RectangularH3.Packed5.GF5ShardF42772.exact_grid_77_0412 : GridSpan 4 27 72 77`
で供給可能。新しい幾何や数値再検査は不要。原P38ソースが参照する
公開別名は `Packed5.GF5ShardF42772.exact_grid`。
必要なのは新証拠よりも一貫した閉包と正確な3宣言の実消費。
`no_second_deficit_after_g29_and_d2_both_0203` の型に現在点の明示的な
Capを加えない（P37のCapが次段Scopeの.2.1にある）。
この1点のcutはE=L+2層の全閉鎖であり、firstAxes全域でも
smallDeficit全域でもない。

## 13枝：各葉を閉じるときに必要な命題

すべて `Strict a b c → P37 a b c → Cap P37 a b c → 葉条件 →
GridSpan a b c (expected a b c)` または同仮定からFalse。
列はV24の紙面入口であり、Lean済みとの主張ではない。
詳細の正確な葉条件とページは Continuation-1140/Audit/RESIDUAL-13-V24.ja.md
（Coverage.lean の `Piece` と照合済み）。旧枝は重複し、葉数は残存数ではない。

| 旧葉 | V24から実GridSpanを供給する際の境界 |
|---|---|
| firstAxes | a=4→8.1/6.15、5≤a≤11→8.8、a=12→8.4。SIX_ONE/Archive/D2の受理範囲を越えない。 |
| largeFirst | a≥48だけで解析的外側とはならない。8.15/8.17外側、8.1の短い第三辺、8.22中央、8.21 I上側を分離。 |
| smallWide | 13≤a≤24,b≥65：8.4後続のc/E分岐。X.2のa≥25を落とさない。 |
| early | c≤LとL<c≤L+4を分離。7.32(1)はa≤24条件付き。 |
| smallDeficit | E≤3bはE−L=2とは別。Case3a/HIGHERの実切断条件の補集合で確認。 |
| smallLower | 8.4→7.32(2)→付録Sの未受理実証人。元配置・第三標点の照合。 |
| smallUpper34 | 8.4→7.27、7.32(2)または付録Sの該当枝。上側とb≤34の双方。 |
| smallUpper35 | b∈[35,64]の別枝。上側の実消費。 |
| outer | 25≤a≤47,400a≤bは8.15の幅条件内。ただし当該公式Valid/実幾何の受理を今回確認できていない。 |
| braid | b≥100aの外側と内側8.22/8.21 Iを分離。c≤L+bとc+6≤2Lを混同しない。 |
| projective | 外側と、残る内側の中央末尾／上側を分離。 |
| centered | 25≤a≤47,b<4a、中央 t≥5。X.3の箱成功なしにX.2の全像を主張しない。 |
| upper47 | 上側8.21 I。中央X.2を適用せず、上側の消去・配置を読む。 |

現時点で全称の閉鎖が確認できる新しい旧葉は0。これは全枝が非空という
主張でない。既受理の `partition` は任意自然数の算術被覆であり幾何ではない。
V24定理9.4に対応させた `V24ResidualRoute1140.lean` は
1140 Operations/TICKET-STATUS.json では *not-dispatched*。これを
受理済みの代替routingとして使わない（元の `partition` のLean受理とは別）。

## 既存の広い切断は再計算対象外

`OfficialAfterAllPencilSpare0243.lean` の hit は
`ShortPencil.Wide.Certified a b c ∨
 (Packet.Multi.Spare.Slice a b c (expected a b c) ∨
  Packet.Multi.Spare.Slice b a c (expected a b c))`。
`OfficialAfterAllBoundaryMatching0702.lean` は
`Boundary.Matching.Covers` の全称切断。同じ定義を満たす証人を
現行枝から新規発見と数えない。祖先の旧条件を削ってこれらを広げない。
なお BAND の92–95は同rank区間だが、`band_hit_on_p34_is_right_0027` により
当時のScopeで有効な代入は c=95 のみ。D8/D7/D9の受理済み輸送、G29固定点、
既受理HIGHER・高欠損・CENTERED等のcutも祖先に保持される。

G9当該実定理 `g9_even_wide_special_schedule1207` にはさらに
`ht : 6≤t`、`ha : 2*t+1≤a`、`hFour : 4*t≤L` が明示され、
a=4不交差はこのうち最初の二つだけで従う。G9全般にこの条件を拡張しない。
