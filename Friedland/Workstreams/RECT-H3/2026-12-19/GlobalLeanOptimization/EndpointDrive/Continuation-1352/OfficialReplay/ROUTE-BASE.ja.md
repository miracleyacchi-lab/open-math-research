# 13:28：P37直接消費と原P38経由の比較

現行の受理根は `RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 : H3Exact ↔ Ends scopeAfterG29D2425660203` (P37)。これを仮定しただけの成果を公式更新と数えない。

* **直接**: 新規 `P37ConsumeBothWitnesses1328` は、受理済み union Valid と元 `afterHit_iff` / `all_iff_ends` をそのまま消費する。一般 `P` に対し `(H3Exact ↔ Ends P) → (H3Exact ↔ Ends (afterHit P d2OrG9EvenWideHit1300))`。第2欠損消滅は同値とは別であり、元の第2欠損分類の順方向を渡す。新しい残存集合に対する `Cap` は仮定しない。原P38の中間定理を経由しない。
* **原P38**: 元 `OfficialD242772AfterP370203` は P37 と GF5 の既受理証人に直接依存。Valid・公式同値・第2欠損空性の3宣言を区別する。次に既受理 `ThirdG9EvenWideValidP371300` を消費するだけでよく、別Scope生産者は不要。この原経路は P37 が現行の原インポート配置で復元できた場合の第一候補である。
* 直接 union 証明が依存する `P38ScopeInterfaceRelink1237` と原P37の先端 `ThirdOfficialAfterRestored387Ends` は、`Scope`/`Cap`/`Ends`/`afterHit`/`Valid` など12公開名を重複生成する。単に原P37の .olean を追加するだけでは混在となる。別配線で387の生産側も分離して、定義の一致と全域の再検証ができる場合にだけ直接経路を使う。
* 原17先端は観測グラフ上すべてP37から到達する（`P37-REVERSE-FRONTIER.tsv`）。各経路の依存数は元の固定manifestに見える範囲で、未回収の奥の辺は数えていない。未来の最終ルートの起動やRSSを保証しない。
* `Pending/` の3本は意図どおり未起動。原P38と直接経路を全量で二重構築せず、現時点では必要な歴史バイトと、原経路で不足が長い箇所の別境界を分離して進める。旧分類器ピンを変更しない。
