# SMALLDEFICIT・偶数 a=5 最下端（2026-12-23 04:50 継続）

## 無条件成立と公式消費
- RectangularH3.StarBlocks0338.even_star_grid {n : ℕ} : GridSpan 5 (8+n*2) (9+n*2) (18+n*5)
- RectangularH3.StarBlocks0338.even_five_bottom_grid {m : ℕ} (hm : 5≤m) : GridSpan 5 (2*m) (2*m+1) (expected 5 (2*m) (2*m+1))
- RectangularH3.Backwards107.valid_five_bottom_even0411 : Valid fiveBottomEvenHit0411
- fiveBottomEvenHit0411 (a b c : ℕ) : Prop := ∃ m : ℕ, 5≤m ∧ a=5 ∧ b=2*m ∧ c=2*m+1
- Exit: StarEvenExit0411.olean 50ee7cd7a5cad7a6742e9edb1ad232e113e479ce979fc299bbb62edc89a7b9b0。Strict 2.005秒/RSS2596860KiB、監査1.610秒/RSS2564800、独立4.697秒/RSS2267332、標準3公理。
- Valid: FiveBottomEvenValid0411.olean 9bc1b7f71f02d4642f7c1d6dd01e30916426ecfd7e94a72ff18357a484eaa8f6。Strict2.319秒/RSS2798644、監査1.857秒/RSS2778412、独立4.346秒/RSS2470240、標準3公理。
- root担当の EvenFiveCutP310450 において `RectangularH3.Backwards107.official_after_even_five_bottom_0450 : H3Exact ↔ Ends scopeAfterEvenFiveBottom0450`、 scopeAfterEvenFiveBottom0450 := afterHit scopeAfterOddFiveBottom0411 fiveBottomEvenHit0411 が実消費され strict/audit/K 合格。root object c71c709b223cf174bab6ff6535a1b91109b4e72636d5c1f98ff372132f06c9db。空選択復元・遠隔保存はroot担当の結果による。H3全域を証明したとは言わない。

## 実証人
mod5 の同一支持原配置 `local-5p8.npz` から core 5×8×9, r=18 と local 新2×2葉 5×10×11, r=23 の射影190行を生成。core 396/396 packed wide words、360/360 projected rows、local 598/598 words、190/190 projected rows の実際のチェックを厳格・独立で全て受理。旧受理の交差 seed と星ブロックの結合・同一非零積を直接消費。R, W, Q は実接行列の作用をチェックする決定論的証明書であり、外部計算を公理化しない。

`wide_input_fast` と `projCheckFast_sound` は旧検査に数学的に等価。`projRange_sound` を抽象データで先に証明し、個別データ上の閉 Bool 証明だけを decide +kernel で処理。初期48/24/12行の依存型書換で22秒停止、RSS低下でも停止した事実を Failures に保持。抽象化後、48行例 strict5.856/K8.285秒、メモリ上限内。既受理の先頭12行を重複検証せず、最初の48行を分割し `rangeFin_get` で合成。全 words/rows を `rangeNat_get` と `rangeFin_get` を用いて消費。

物理貼合せは同一 `evenP` の小型XYZリテラルを `evenNativeX/Y/Z` として独立定義、元 local tree と definitional equality、core と packed axis whole-word 読戻し、core→葉への零成分と local actual row mapping を実証明。`EvenCore.complex_witness` と `EvenLocal.complex_witness` を標数0移送まで受理。core の row map が同数の全域に単射になり全射になることは `full_row_surj`（行重複なら任意目標への全射性に反する）から導出し、不要な360行恒等配置検査を停止。すでに受理済みの120行part0は保持、未起動part1/2およびaggregateは不要となり停止。

- `even_core_seed : Function.Surjective ((phys evenP).submatrix (row (.inl ())) (col (.inl ()))).mulVec` (StarEvenCoreSeed0450)
- `even_local_seed : Function.Surjective ((phys evenP).submatrix (row (.inr (.inl 0))) (col (.inr (.inl 0)))).mulVec` (StarEvenLocalSeed0450)
- 全証拠が同一の物理配置・実接行列であり、交差の別証人は既受理共通非零積によって同時化される。

## 検証と保存
64新規paired receipts（old StarEvenCoreRData0411は旧凍結票照合のみ）。合計純strict 213.645秒、audit114.991秒、独立331.876秒。最大RSS（対応順）3247972/2778412/2936476KiB。待機・失敗は LANE-EVENTS.jsonl、Failures、各 guard.tsv に別記。既合格奇数 a=5 は再走せず。ソース、olean、strict/Kログ、受理票の4 SHAは受理票から再読戻し確認済み。標準3公理のみ、固定計算資源。old odd and previous even input archives は PRIOR-*READBACK、Inputs 参照。新規成果の GitHub 固定SHA、公式根の全依存空選択再現は root 担当で保存する。未起動ソースは Unused、失敗経路を Failed に分離。PENDING.txt 空。実公式根の外側の残存数学義務はrootの残域監査に従う。
