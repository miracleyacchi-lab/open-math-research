# 第三ギャップ：公式端点と未閉部分

検証済みの範囲：
- 歴史的有限負枝 387 形式は `historical_negative_387_closed` （追加仮定なし）で固定。
- `official_after_finite_negative_387_ends_next` は公式 `H3Exact` と `Ends (afterHit full finiteNegative387HitNext)` の同値。hit は厳密に「c=a+b+1 かつ (a,b)∈historicalNegative」。387を二重計上しない。
- この変形は公式端点の残りを証明するものではない。元の Strict と残存域の端点条件を保持。Middle を import した OpenCells 版は別キュー。

残る論理上の区分（網羅性の Lean 未接続も明示）：
1. 負枝：公式 `ThirdNegative107` の条件を旧 `negativeCandidate` と照合し、`literalRank=expected`、四幅例外、window の同値を固定章の元の量化で供給する。旧 `remainingMasks` の 387 鍵を公式判定に読む段階と、すでに閉じた 387 上の GridSpan を混同しない。既存の unified mask と Wing mask は出力が実証明を指す包含を確認してから除外する。Archive の既証明分は論理的には除外候補だが、固定 import 下での被覆未確認分は別記。
2. 正の薄枝：`ThirdThin107` の範囲内でのみ matching の条件を使用。D=(a+b−2)+(a+b+1)=2(a+b)−1、r=ab%D として、matching の算術門 `r≤2 ∨ r+1=D` の補集合は `3≤r ∧ r+2≤D`。同値を数値候補の排除ではなく実 matching テストへ渡す。すでに実証明がある matching は残りに含めない。
3. 正の薄枝の補集合：元の幾何で G9（等号）、WIDE（検証済み較正範囲かつ a≥3s）、G28→G29/G30/G31（2s+1≤a<3s）を照合する。これらの実幾何と点別前提が取れたものだけを除外する。一般の (G29) 数値検証とは区別。

検証方針：上流名を複製した互換モジュールと本物の `Reuse107` を同じ import 閉包で併用しない。固定原章 `OfficialCore107` と `Reuse107` の最小断片から生成した Ends 版と、未検証の正薄・Archive アダプタを区別する。公式提出なし。
