# (25,47,75;608)の8残差と実消費の順序

依存確認だけで、モーメント再算出・元の受理ソース変更・Lean再実行はしていない。現行根でこの形式が必要なことは Continuation-1703 の G29PilotScope1703 で受理。以下の「未確認」は、調べた成果物に Actual/Prefix の両方が見当たらないことを意味し、数値上の候補がないことや別証明の不可能性ではない。

|固定残差|物理行列|次元|保存Padé法の必要観測|根拠のある現状|
|---|---|---:|---:|---|
|010|Small01.Bank0.exactScaled|1041|2082|17:03保存時は936まで実境界＋Actual＋Prefix受理。非特異性自体は未供給。今回新窓の正式位置は別の受理ログに従う。|
|011|Small01.Bank1.exactScaled|1042|2084|過去の右バンク320/1042の行係数照合は純粋に空間方向。A0復元レシートは時間算術であって現行の物理＋Padéプレフィックスではない。|
|230|Small23.Bank0.exactScaled|1030|2060|固定入力・数値証明書・A0ソースあり。両端証拠の組を確認できず。|
|231|Small23.Bank1.exactScaled|1028|2056|同上。|
|450|Small45.Bank0.exactScaled|961|1922|同上。|
|451|Small45.Bank1.exactScaled|960|1920|同上。|
|670|Small67.Bank0.exactScaled|807|1614|Tail0と元実行列上の1行×8列のAX=Iは13:53で受理。14:22に元行1のテープ読戻しも受理。全行・全列、det非零、全観測には拡張しない。|
|671|Small67.Bank1.exactScaled|809|1618|固定入力・数値証明書・A0ソースあり。Bank0の受理をBank1へ読み替えない。|

寸法と必要長は11:04保存の RESIDUAL-INPUTS.tsv。第二〜第八の所要長の合計は13,274（旧Padé法の元の総長であって、受理済み物理区間をすべて数え直した残量ではない）。密807次・1041観測短縮の停止判断は維持。

実残差基底の順序は Tail0/Tail1 の exactScaled と一致する必要がある。保存された G29Fixed38OfExactTails.lean の条件付き消費の型は
`RectangularH3.External.G29.grid_fixed_g29_of_exact_tails (h : SmallExactTails) : RectangularH3.GridSpan 25 47 75 608`。
SmallExactTails は4組それぞれの実左・実右の8個の det ≠ 0。各組の `SmallXX.original_small01_of_exact_tails` は
`tail_det_of_scaled` → `leading_from_exact_tail` → `actual01_surj_from_leading` と通過し、元の `owner/originalRoster/exp01/fullRows01` と共通のclassifyに対するブロックの全射（Fin 38の0/1/2/3）を返す。残る34ブロックは `original_fixed34`。この組立のソース存在は4組の非特異性や最終公式受理を意味しない。第一残差には `exact_left_det_ne_zero_of_tail_0941` が厳格・独立合格済みで、実モーメントが唯一の追加供給。残差間で同じ法・同じ生成枠を共有することを、元物理行列の同値や一方のdetによる他方のdetの証明とは見なさない。

再開時は、各Bankの同一物理読み戻し→境界/全観測→Padé/Bézout→実det→組の全射→元34との合成→実GridSpan→現行根の右端75除外。保管のA0算術数・部分係数・実Actual+Prefix・det・全体出口を別々に記録する。
