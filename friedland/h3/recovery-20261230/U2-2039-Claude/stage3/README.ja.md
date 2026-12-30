# 長方形H3　U2 継続作業の返却（Claude、第3段）　2026年12月31日

**R（`claudeU2Closed`）の無条件証明はまだ得ていない。** 本段で、main 系統の証明を small 系統へ移す自前の結合環境 `JoinedClaudeA` を作り、R の正確な型のままで次の二つを検査した。

```lean
-- 仮定なし
theorem RectangularH3.ClaudeU2.r1315 :
  Reduction980.secondPort1113 (Reduction980.after1267 S) ↔
  Reduction980.secondPort1113 (Reduction980.after1315 S)
-- 01 の1形式だけを仮定
theorem RectangularH3.ClaudeU2.r1324 (g01 : GridSpan 5 18 30 53) :
  Reduction980.secondPort1113 (Reduction980.after1267 S) ↔
  Reduction980.secondPort1113 (ClaudeU2.after1324 S)
```

S は受け渡し型 `U2Sector40.trim1112 (Reduction980.tail1098 U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094)` そのもの（`lean/VerifyR.lean` で完全な式を書いて照合）。`after1324 S := rest1160 band5 (after1315 S)`、`band5 a b c := a=5 ∧ 15≤d ∧ b<6d ∧ 5d≤4b+8`（d=E−L）。

## 1. 結合環境 JoinedClaudeA

* 生成：`join/ClaudeJoinA.lean`（`lean --run`、LEAN_PATH は small 系統、環境変数 Y_MAIN に main 系統のパス）。基底は `BoxAA1315` と、main 側が使う Mathlib 等227モジュール。U1_Handoff を要する JoinedV1270 は使わない。
* main 系統の 6,652 モジュールから、S の4定義、`SmallW.Raw.whole1293`、`SmallW.Raw.whole1314`、`ClaudeP3.closeTop`・`reduceTop`・`tops8_r`・`Tops8Goal`・`g02`〜`g08` の依存閉包を、`Environment.addDeclCore`（doCheck=true、心拍上限なし）で 8,540 宣言、依存順に再検査して加えた（`records/ClaudeJoinA.log`、5,032秒）。
* 既に基底にある同名の宣言は、型・宇宙・値を main 側と比較した。不一致 **0** 件（MISMATCH 0）。従って移した定義の意味は main 系統と同じ。
* 各定理の公理は `#[propext, Classical.choice, Quot.sound]`。
* 生成物 `JoinedClaudeA.olean`（157,350,720 バイト、SHA-256 6ee7aaff…6daf）を zstd 圧縮し 8MB ずつ分割（`objects/JoinedClaudeA.olean.zst.part000`〜`005`、`parts.sha256`、`whole.sha256`）。
* 独立再検査 `leanchecker -v JoinedClaudeA` の結果は `records/check.times`。

## 2. R 側の定理（small 系統、JoinedClaudeA の上）

`lean/ClaudeR1315.lean`：`mid : midPort1293`、`ready : ready1315`（移した whole1293・whole1314 から）、`r1315`、範囲から格子述語を外す一般補題 `portRest`、`band5`、`after1324`、`r1324`。厳格コンパイル済み、`leanchecker -v ClaudeR1315` rc=0。

## 3. いま残っている正確な型

```lean
GridSpan 5 18 30 53                                         -- 01
Reduction980.secondPort1113 (RectangularH3.ClaudeU2.after1324 S)
```

二つが示されれば `(r1324 g01).mpr` で R、さらに `Unified269.second1270.mpr` で元の U2 が出る（second1270 は JoinedV1270 側にあり、こちらの結合環境にはまだ移していない）。

## 4. 残余の規模（第2段の下見の再掲、証明ではない）

a=5、b<94 の階数右端で、E≤3b、L+5≤c、E<d²、band5 の外、CurrentP71.hard を満たす形式 2,053（R の他の列による除外は数えない上界）。うち既存の模型＋比率で閉じる見込み737、模型があり比率なし46、b−3≤d≤b−2 が65、d≥b−1 が1,205。既存の模型（precut 系）は全て d<b−a+2 を要し、第24版 §6.110（d≥b−a+2）と第8章の高欠損側が未形式化。a=6〜8 も同じ構造と見込む。
