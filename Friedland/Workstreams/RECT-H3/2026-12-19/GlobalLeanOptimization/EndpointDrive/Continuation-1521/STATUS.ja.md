# 2026-12-22 15:21 JST 長方形H3 継続
基準SHA 15ab8f3448c70b832327e320f0329822561ed681（実ブランチ照合、基準7件を固定Git読戻し）。研究ブランチのみ。第4版・統合稿・V24・既受理物は上書きせず、公式提出・PR・CI変更なし。
## 公式祖先の実復元（今回の新規公式除外は0）
- 指定4原集約、29未受理分割行の全てを原出力SHA一致で受理。A22B1先頭2行は再走せず、対象31行全格納。原387の数値未復元0。
- 旧223集約 ThirdFiniteAllocationGridLatestRestoredNext (bd65447…) は実選択閉包215ノードで独立K 2.345s/2,331,136 KiB、新160集約 ThirdFiniteAllocationGridResidualNext (6233b81…) は323ノードで独立K 3.255s/2,842,296 KiB。旧バイナリを再ビルドしない互換選択上の独立検証。初回旧223テストは実行PATH欠落でK未実施、修正後の実ログを区別。
- 元分類器 ThirdHistoricalNegative387Next source 2c167a5…、object 6300019b… を厳格・独立K・標準3公理で受理。原Closed (ffb9bee…) を438ノードの実選択上で独立K 4.307s/2,992,932 KiB合格。
- RectangularH3.Backwards107.official_after_finite_negative_387_ends_next : H3Exact ↔ Ends (afterHit full finiteNegative387HitNext) を元ソース・元object 4a0c2ec64ad4a464ba0fad15cccf89b6825e1ca3046ed1d32888ac9ba2fb7fcc で受理。厳格2.724s/3,245,824 KiB、独立2.843s/2,818,528 KiB、標準3公理。
- その直後の Matching / Pencil / Spare の原公式消費もそれぞれ厳格・独立・標準3公理で旧出力SHA完全一致。原次の OfficialAfterSpareSixOne には原 SixOneActualCriticalGrid が必要。D1Balanced, OddBudgetD1, DeficitNat を欠損バイナリ限定で元SHA一致復元した。元幾何を再証明せず残りη物料を調査。A16全5分割およびA15 Part00/01、A14 Part03の原証拠を復元したが、それらはA16の公式同値とは別。
## P37/P38
歴史的現行公式 P37: RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 : H3Exact ↔ Ends scopeAfterG29D2425660203。
Ends P := ∀ a b c, Strict a b c → P a b c → Cap P a b c → GridSpan a b c (expected a b c)。
確認できたnative互換の静的選択 P37 は1855研究モジュールと127標準境界、P38は2004研究と127標準境界。直近未復元3件 Case3aLocalAbstract0848、Case3aLowLive0848、Case3aRootReduction0848。これは総欠落定理数・数学的未証明数ではない。LowLive/RootReductionはA14〜A16等の旧公式文字通りの鎖が必要。P37/P38の最終strict/Kは起動していない（依存復元）。P37の二宣言実供給後にのみP38と偶数・奇数G9を累積消費可能。新規公式除外0、H3Exact未完。
## HIGHER/Case3a
HIGHERの旧公開モジュール名 HigherWideSqrtScope1828 が、既受理 Thin1419 の同じ定理を重複なしで読込：Strict4.417s/K5.458s、標準3公理。全Q証明も広幅平方根幾何も再証明していない。新たに未探索の固定1248/1226アーカイブから32旧受理オブジェクト、1159の7ピン物料を真正SHA照合して回収。57件の再構築候補を34原入力に縮小。終了時11/34原入力は新規受理のobject旧SHA完全一致（23欠損）。共有Schubert 1159名の旧accepted1237からの薄境界も標準３公理で両検証合格。Case3aLocalAbstract0848 の元境界、標準複素代数閉性とValid及び実公式根を同一選択上で消費する必要がある。
## 奇数G9
新規 g9_odd_wide_at_least_three1521 は正確な expected と原純広幅条件から 3≤u を導く。thirdG9OddWideHitNoMin_iff1521 により最小通常ペア条件を外したものが旧Hitと同値。valid_third_g9_odd_wide_no_min1521 は Strict と NoMin Hit だけから GridSpan を供給。厳格11.347s/独立10.914s、標準3公理。既存域と同値につき新規領域増加0。奇数u≥3の混合バンクの実配分はなお未受理。例(14,117,155;894)は算術条件を満たす候補でP37所属未確認。
## X.2 / CENTERED
- 元所有者の source 可逆補完を構成し、actual receiver split と normalized quotient の元P,R読戻しを受理。同じ物理ガードの前提から、元チャートの値を保存する結果。全所有者の共通非空hGは未供給。
- 実K基本列の基底と未使用extra列の実shearを受理。保護列、元所有者、同一物理商を保持する。残余非基本列・carry・番号・例外、全Hall、真のM,d,Lのh0,hReadは未完。native読戻し22秒停止を分離、未受理ソースも区別して保存。
- CENTERED(25,76,157;1166)の元58段の所属判定は実P37の未復元により未起動、祖先Capは既受理保存。元数値証明書の欠損を幾何反例と混同しない。13葉を全域証明としない。
## 計算規律
Lean4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474、-j1 -M3350、warningAsError、strict/audit 22秒、独立17秒、共有ロック、MemAvailable床4450000 KiB、許容propext/Classical.choice/Quot.soundのみ。旧既受理物の再計算は行わず、失われた依存物のみ必要最小限のソース/選択閉包復元。実測 RUN-METRICS.txt は新規 paired receipts の純時間と待機を分離し、K-only3件は別ログ。受理件数をH3全体の達成率としない。
