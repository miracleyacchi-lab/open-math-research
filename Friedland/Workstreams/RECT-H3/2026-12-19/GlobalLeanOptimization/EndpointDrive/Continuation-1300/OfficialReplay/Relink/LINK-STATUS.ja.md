# 13:00 P37 / P38 別配線チェックポイント

## 同一閉包での両証人の実消費（公式根とは別）
- G9受理済み閉包は以前 `Coverage` の厚型 5d02ef88f37672ee78b41c56ff35ccd4c3f224ad0d28b66e0ec3a1f08658ee50 を選択したが、P37・D2は薄型 1934c9ab8dcd0b4fa7c88afd2a62e5d1e4cef8ecc0598c2abd399ef13410445c を選択する。両ソースの差は先頭の import (`Lean` / `Lean.Elab.Tactic.Omega`) のみ。共有 `Target`, `GridBase` は原バイト一致。薄型を明示し、旧モジュールは一つも置換しない。
- `ThirdG9EvenWideValidP371300` は既受理の幾何 `g9_even_wide_grid1237` を消費する、新しい別名の数値述語・証人。受理元 `ThirdG9EvenWideValid1237` との source 差分は二つの別名のみ。厚型 receipt の流用ではなく、薄型で新宣言をstrict / 独立K / 公理監査。
- `P38BothHitWitness1300` は薄型G9証明・既受理D2端点証明をともに実消費して `RectangularH3.Backwards107.valid_d2_or_g9_even_wide_1300 : Valid d2OrG9EvenWideHit1300` を証明。旧 `GridSpan 4 27 72 77` や `g9_even_wide_grid1237` そのものは再計算していない。
- `P38AncestorCapOrder1300` は固定された元 `afterHit`, `Cap` の順序交換、`P38BothHitWitness1300` は同じ残存入力に対する一括除外との等号を証明。元 `P` および祖先 `Cap P` が必ず残る。子のCapは同じ高さの祖先Capから導出。expected、Strictなしの定義変更なし。
- ガード付き read-only header inspection: 旧G9は257解決、うち205研究。代替薄型G9とD2の結合は421解決、うち368研究。前者と後者で共有255オブジェクト中異なるSHAは Coverage のみ。P37側と共有する候補オブジェクトは従来44中1差分、薄型結合58中0差分。P37本体を読み込んだカーネル検証ではない。選択済みオブジェクトへの独立Kについて、歴史証拠はその受理票、新消費側はその新受理票で分けて管理。
- `pending/OfficialAfterD2AndG9EvenWide1300.lean` は原P38 (元ソースSHA 01dfd0ddb502740556ac58b5e0e412a2799b4fd49bc9688c74deef43011db2b2) と薄型G9を実際に import する設計。P38根閉包未復元で未起動。追加Cap引数なし。合成定理・公式除外数は0のまま。

| 新モジュール | strict / audit / 独立K (秒) | strict / K peak (KiB) |
|---|---:|---:|
| P38AncestorCapOrder1300 | 1.898 / 1.587 / 2.830 | 2560704 / 2237592 |
| ThirdG9EvenWideValidP371300 | 4.383 / 2.963 / 7.140 | 2740252 / 2410576 |
| P38BothHitWitness1300 | 3.614 / 3.075 / 7.932 | 2790120 / 2459032 |
許容公理は propext / Classical.choice / Quot.sound の範囲内。個別時間はキュー待ちではない。

## 387別配線（未起動の生成器と候補）
`generate_387_relink.py` は固定ソースSHAを照合し、import名だけを変更して逆変換が原本文と完全一致することを検査する。選択 `.olean` のSHA、入手済の新規受理票（4ファイル）を検証し、受理できる未供給依存を名前ごとに明示する。未供給がある場合は既定で停止。--draft 出力は proof source only。`pending/387` の生成時点で residual の23葉 = 旧7 + A19B0/A29B0別配線2 + 未供給14（101行・4,712非零項）。古い223集約は32葉。classifier・closed・official-cutの全宣言を保った五つの別モジュール。Numeric / Dispatch の推移的選択が揃うまで一括投入しない。

## HIGHER別配線
`HigherActualEdgeCommonOpenRelink1300`, `HigherActualEdgeAffineTableRelink1300`, `HigherActualEdgeLiteralReadbackRelink1300` および `FiveCoreScalarLocalPivotsRelink1300` は受理済み。原の同じ結論を持つ宣言本文を保ち、不要な `FiveCorePhysicalCommonGeneric` を外して P37 pin `ContactOpen` の `Generic`/ `generic_forall` を直接消費し、必要な標準 imports を明示した。元SHA候補とは別、旧原17入口を削減したとは数えない。

high/RESTORE-PINS.tsv はHIGHER別宣言のソースSHA・直接importを追跡する。検証receiptがあるモジュールのみ受理とし、候補ソースの存在と区別する。既受理の原定理は上書きしない。次の実依存は JoinedKernel → ContactReadback / RecordLoads、RecordLoads + HeightSlots → ObstructionPullback → ObstructionHit → WholeRecordObstruction → CoreScalarFibre → AnchoredFibre。ContactReadback + ScalarLocalPivots → TwoContactPivot → TwoContactPhysical。後段の固定コアslot-hitは ProjectedCells と TwoContactPhysical をともに必要とする。

P38D2G9Disjoint1300 も受理。G9 even-wide hit なら L a b + 2 < deficit a b c。よって不足2の点でG9を先に除外しても旧Scope+Capと同値であり、祖先Capを失わない。strict 3.235秒、監査2.940秒、独立K7.509秒、ピーク2,801,356 / 2,459,352KiB、標準3公理。これは実際の領域非交差と公式系の入力保存であって、公式根の新しい切断ではない。
