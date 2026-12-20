# Case 3aの範囲監査
基準コミット 6f311c097332f13084b06f37b23f36f45e8ca0ae の `Continuation-0828/Verified/SharedSpineCase3aFinalActual/SharedSpineCase3aFinalActual.lean`、定理 `RectangularH3.SharedSpine.Literal.actual_case3a_grid [IsAlgClosed ℂ] {a b c : ℕ}` は、Strict、13≤a、L+10≤E、2·(E-b)≤b の下で GridSpan a b c (expected a b c) を与える。余法線・接触・Schubertの既合格証明は再検証していない。

* `Case3aScope0848.halfGuard_original_iff0848` は Nat の切り捨て減算を含めて任意 E,b で 2·(E-b)≤b ↔ 2E≤3b。E≤b なら左辺の減算は0、右辺は自動。E>b は通常の減算。E=L+f、a≥2 では盤幅 b≥2(a−2+f) と同値。原条件 L+1<E と今回の L+10≤E の差は厳密に f=2,…,9（現行残存・Strict・同階数端点条件との交差を取る）。f=7,8,9 の幅下限は順に2a+10、2a+12、2a+14。
* `ThirdArchiveOutsideActualNext.third_archive_outside_actual_next` と `thirdArchiveOutsideHitNext` の受理済み出口には c=a+b+1 が入る。a+b+1 の外まで E≤L+6 を除外したとは扱わない。
* 旧固定ソースの `RectangularH3.AxisGraph.Many.strict_through_sixth` は Strict、E≤L+6 から GridSpan を返す正確な一般定理。履歴 c6cab75e84e4975c24e842bc53fe0d92b6df7419 の `Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave42/Sixth/DependencyDelta/src/Early45Terminal.lean`、同ディレクトリの `Early45Terminal.log` は strict exit0、61.24秒、peak 2257912 KiB、標準公理のみ。ただしその実行は -M4600。現行固定上限・独立カーネル・公式根までの再利用可能な依存閉包は今回の照合では確認できず、新規再計算や広い除外はしていない。
* f≤7 の原証明は固定コミット 2bfecbd4aad869f184fe6682761741fa952b612c、`Friedland/Workstreams/RECT-H3/2026-12-15/all-normal-layers-through-seven-and-superquadratic-width/PROOF.md`。一般 d4–7 と small-d456、small-d7 を区別。f8/9 は f70b09a79db95ca44c55c0a1eed4457b3b448250、`Friedland/Workstreams/RECT-H3/2026-12-15/normal-eight-nine-and-coupled-cauchy-modules/PROOF.md`、D8/D9 の一般構成と残余証明書。これらは原数学の供給源であり、現行公式Lean除外ではない。
* (13,36,360;414)、(13,38,375;437)、(13,40,391;460) は f7、8、9 の実端点候補。現行カットへの所属を `Case3aLowLive0848` で確認する（算術のみ、GridSpanの証明ではない）。
* 新しい除外の入口は `sharedSpineCase3aHighHit0848` に限定し、標準の Mathlib `Complex.isAlgClosed` で特殊化する。幾何側と残存同値側を分離して測定。公式環境での最終統合・提出は未実施。
