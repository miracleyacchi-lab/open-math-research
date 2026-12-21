# HIGHER 広幅平方根枝：公式consumerの状態

## 物理Hit供給（受理）
RectangularH3.Backwards107.higherWideSqrtHit1828 は、350≤b、2b<E、4E<5L、L+2f<f²（f=E−L）のNat述語。負になる減算を仮定せず、最後の式をℚで L<f²−2f に送り返す。
RectangularH3.Backwards107.higher_wide_sqrt_hit_grid1828 {a b c : ℕ}
  (hs : Strict a b c) (hh : higherWideSqrtHit1828 a b c) :
  GridSpan a b c (expected a b c)
厳格3.684秒 / 3,340,136KiB、独立5.444秒 / 2,899,772KiB。propext、Classical.choice、Quot.soundだけ。Scope/Validの旧大依存をこの物理供給モジュールにimportしない。

## 最新公式根での消費（未受理）
保留ソース OfficialAfterHigherWideSqrt1828.lean は、同じ述語を受理した供給として Valid に直接渡し、既存の afterHit_iff と all_iff_ends で H3Exact ↔ Ends scopeAfterHigherWideSqrt1828 を作る。
根は accepted official_after_a17_fifth_d9_and_d7_1104。ACTIVE-OFFICIAL-LEAN-PATH を旧受理時の順で使用。ソース・オブジェクトは OFFICIAL-INPUT-PINS のSHAで固定。通常Lean 4.33.1 -j1 -M3350 -DwarningAsError=true、共有ガード不変。R1は5.265秒、ピーク3,489,280KiBの interpreter メモリ例外で停止。独立未実施。同じunionを再試験せず、公式根からの除外はまだ主張しない。物理領域定理の無条件Kは維持される。第4版、統合稿、旧合格成果、公式提出は変更なし。
